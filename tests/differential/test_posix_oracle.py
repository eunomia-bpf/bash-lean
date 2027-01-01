"""Compare the filesystem oracle with Linux in disposable fixture directories."""
from contextlib import ExitStack
import errno
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from urllib.parse import quote


ORACLE = Path(__file__).resolve().parents[2] / ".lake/build/bin/posix-oracle"


class PosixOracle(unittest.TestCase):
    def setUp(self):
        self.calls = []
        self.expected = []
        self.stack = ExitStack()
        self.addCleanup(self.stack.close)
        self.root = Path(self.stack.enter_context(tempfile.TemporaryDirectory()))

    def record(self, expected, *args):
        self.calls.append("\t".join(str(x) for x in args))
        self.expected.append("OK\t" + expected)

    def compare(self):
        self.record("BYE", "QUIT")
        proc = subprocess.run([ORACLE], input="\n".join(self.calls) + "\n",
                              text=True, capture_output=True, check=True)
        self.assertEqual(proc.stdout.splitlines(), self.expected)

    def test_shared_offsets_and_bytes(self):
        # The host inherits standard descriptors. The oracle starts empty.
        fd = os.open(self.root / "f", os.O_CREAT | os.O_RDWR, 0o600)
        self.stack.callback(os.close, fd)
        self.record("FD\t0", "OPEN", 1, "/f", "creat,rdwr", 0o600)
        dup = os.dup(fd)
        self.stack.callback(os.close, dup)
        self.record("FD\t1", "DUP", 1, 0)
        data = bytes(range(256))
        self.record(f"NAT\t{os.write(fd, data)}", "WRITE", 1, 0, data.hex())
        self.record(f"NAT\t{os.lseek(dup, 2, os.SEEK_SET)}", "LSEEK", 1, 1, "set", 2)
        self.record(f"BYTES\t{os.read(fd, 7).hex()}", "READ", 1, 0, 7)
        self.record(f"NAT\t{os.pwrite(fd, b'Z', 12)}", "PWRITE", 1, 0, 12, "5a")
        self.record(f"BYTES\t{os.pread(dup, 23, 0).hex()}", "PREAD", 1, 1, 23, 0)
        self.record(f"BYTES\t{os.read(dup, 256).hex()}", "READ", 1, 1, 256)
        self.compare()

    def test_intermediate_symlink_with_trailing_slash(self):
        (self.root / "d").mkdir()
        self.record("UNIT", "MKDIR", 1, "/d", 0o755)
        (self.root / "d/f").touch()
        self.record("FD\t0", "OPEN", 1, "/d/f", "creat,rdwr", 0o644)
        os.symlink("d/", self.root / "link")
        self.record("UNIT", "SYMLINK", 1, "d/", "/link")
        fd = os.open(self.root / "link/f", os.O_RDONLY)
        self.stack.callback(os.close, fd)
        self.record("FD\t1", "OPEN", 1, "/link/f", "rdonly", 0)
        with self.assertRaises(NotADirectoryError) as invalid:
            os.stat(str(self.root / "link/f") + "/")
        self.record("OUTCOMES\tERR\t" + errno.errorcode[invalid.exception.errno],
                    "OUTCOMES", "STAT", 1, "/link/f/")
        self.compare()

    def test_open_inode_survives_rename_and_unlink(self):
        name = "test % λ"
        path = self.root / name
        path.write_bytes(b"payload")
        self.record("FD\t0", "OPEN", 1, quote("/" + name), "creat,rdwr", 0o644)
        self.record("NAT\t7", "WRITE", 1, 0, b"payload".hex())
        (self.root / "link").symlink_to(name)
        self.record("UNIT", "SYMLINK", 1, quote(name), "/link")
        fd = os.open(self.root / "link", os.O_RDONLY)
        self.stack.callback(os.close, fd)
        self.record("FD\t1", "OPEN", 1, "/link", "rdonly", 0)
        path.rename(self.root / "other")
        self.record("UNIT", "RENAME", 1, quote("/" + name), "/other")
        (self.root / "other").unlink()
        self.record("UNIT", "UNLINK", 1, "/other")
        with self.assertRaises(FileNotFoundError) as missing:
            (self.root / "link").stat()
        self.record("OUTCOMES\tERR\t" + errno.errorcode[missing.exception.errno],
                    "OUTCOMES", "STAT", 1, "/link")
        self.record(f"BYTES\t{os.read(fd, 16).hex()}", "READ", 1, 1, 16)
        self.compare()


if __name__ == "__main__":
    unittest.main()
