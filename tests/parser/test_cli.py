"""Exercise the same executable and byte framing used for the syntax probe."""
from pathlib import Path
import subprocess
import unittest

BINARY = Path(__file__).resolve().parents[2] / ".lake/build/bin/bashlean-parse"


def cli(*args, data=b""):
    return subprocess.run([BINARY, *args], input=data, capture_output=True, check=False)


class ParserCLI(unittest.TestCase):
    def test_source_is_an_operand(self):
        result = cli("--extglob", "-c", "--posix")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, b"parsed\t7\t1\n")

    def test_modes(self):
        self.assertEqual(cli("-c", "echo @(a|b)").returncode, 2)
        self.assertEqual(cli("--extglob", "-c", "echo @(a|b)").returncode, 0)
        self.assertEqual(cli("-c", "echo <(x)").returncode, 0)
        self.assertEqual(cli("--posix", "-c", "echo <(x)").returncode, 2)

    def test_batch(self):
        deep = b"echo " + b"${v:-" * 140 + b"x" + b"}" * 140
        inputs = [b"", b"\xff \xfe\n", b"x &&", deep, b"cat <<E\n\xff\nE\n", b"x|y"]
        frames = b"".join(str(len(src)).encode() + b"\n" + src for src in inputs)
        result = cli("--batch", data=frames)
        self.assertEqual(result.returncode, 0, result.stderr)
        single = [cli(data=src) for src in inputs]
        self.assertEqual([p.returncode for p in single], [0, 0, 2, 3, 0, 0])
        self.assertEqual(result.stdout, b"".join(p.stdout for p in single))
        self.assertEqual(single[1].stdout, b"parsed\t4\t1\n")
        self.assertEqual(single[-1].stdout, b"parsed\t3\t2\n")

    def test_malformed_frames(self):
        for data in [b"3\nx", b"0", b"-1\n", b"abc\n"]:
            with self.subTest(data=data):
                result = cli("--batch", data=data)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, b"")


if __name__ == "__main__":
    unittest.main()
