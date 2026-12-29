# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for the paper `readability-three-bipartite-np-complete`. | Sections 1, 3, 5, 6, 9 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `e0c46662677200c47c85c5cbe0da746ef3ad21fc9eafff8f54325681268f8f56`; of this copy: `7a903d7e2564b9238a96ecbb25f1b8362e786d1bdff32bb6d69d8e473e6be99a`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `cb354bc3031c61b06c04cb4f40bb15e5d5b0722d477069c8235905b4c0fa1f40`; of this copy: `a46fc4b4738bb7e83c847fb48c33b37e9ce6fa7efcbf3991cd7aabae1f8b800c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
