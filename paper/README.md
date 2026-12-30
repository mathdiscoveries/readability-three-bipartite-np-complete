# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation and verification script for the paper `readability-three-bipartite-np-complete`. | Sections 1, 3, 5, 6, 9 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-30-v10 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `compute.py`: the name of the file format it writes is `paper-numbers-v1`; nothing else differs. SHA-256 of the original: `bc561fea3ec3e0fe591fb8aed59e2ed7343a4b164eb1b9b45c101efb94ad26bb`; of this copy: `2036bc06a8b7f51a96b96640628f61be7120d9ee53d3809093ef8adaf992795a`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `cb354bc3031c61b06c04cb4f40bb15e5d5b0722d477069c8235905b4c0fa1f40`; of this copy: `a46fc4b4738bb7e83c847fb48c33b37e9ce6fa7efcbf3991cd7aabae1f8b800c`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
