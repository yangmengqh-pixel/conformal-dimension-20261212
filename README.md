# Nonattainment of conformal dimension on the standard Sierpiński carpet

This project contains the Lean formalization of **Theorem 1.1** for local use. For the standard planar Sierpiński carpet it proves that the ordinary and Ahlfors regular conformal dimensions agree and lie strictly between 1 and 2. For each fixed quasisymmetry control it gives a positive Hausdorff dimension gap uniform over all metrics with that control. Neither conformal dimension is attained. [12 December 2026 manuscript](paper.pdf)



**Declaration of AI use.** This manuscript was generated entirely by AI (ChatGPT using GPT-5.6, GPT-6, GPT-6.2, and GPT-6.3 Astra). The prompter made no contribution to the mathematical ideas, arguments, or exposition presented herein and claims neither originality nor credit for any part of this work.



The reference is the original 23-page PDF. Its SHA-256 is `1d6139eb4048712123c34eac01f0b6b4a489e4e282ec2e9bf5cfca5c1fa88cb4`. [Reference PDF](paper.pdf)

## Install Git and Elan

1. Install Git if `git --version` fails. On macOS, follow the Command Line Tools prompt if it appears. On Debian or Ubuntu, use `sudo apt install git`. On Windows, use the [Git for Windows installer](https://git-scm.com/download/win). [Git installation guide](https://git-scm.com/book/en/v2/Getting-Started-Installing-Git)
2. Install Elan, which manages Lean toolchains and provides the `lean` and `lake` commands. On macOS or Linux, run the command below. On Windows, follow the Windows instructions. [Elan installation guide](https://github.com/leanprover/elan#installation)

   ```sh
   curl -sSf https://elan.lean-lang.org/elan-init.sh | sh
   ```

3. Open a new terminal and confirm that Git and Elan are on your path.

   ```sh
   git --version
   elan --version
   ```

## Select the project toolchain

Run all remaining commands from the directory containing this README and `lakefile.toml`. From the parent attainment workspace, enter it with `cd formalization/conformal-dimension-20261212`.

```sh
elan show
lean --version
lake --version
```

Elan selects Lean **4.37.0-rc1** from the project's `lean-toolchain` file and can install it on first use. Lake uses Mathlib at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and the transitive revisions in the manifest. [Lean toolchain](lean-toolchain) · [Lake manifest](lake-manifest.json)

## Build

For a new local copy with network access, fetch Mathlib's precompiled artifacts and build the library with warnings treated as errors.

```sh
lake exe cache get && lake --wfail --fail-fast build AttainmentCarpet
```

If the artifact download is unavailable but the dependency sources can be fetched, run the build command by itself. Compiling Mathlib from source takes longer.

### Reuse an existing local Mathlib cache

If you already have the pinned Lean toolchain and a cache containing compiled dependencies at the revisions in the manifest, you can reuse them offline. The following example is for macOS or Linux and assumes the cache is at `~/lean-envs/mathlib-4.37.0-rc1/.lake/packages`. Adjust `cache_dir` for your machine. Run the link command on a fresh copy before `.lake/packages` exists. If the path is already configured with the pinned dependencies, run the build directly.

```sh
cache_dir="$HOME/lean-envs/mathlib-4.37.0-rc1/.lake/packages"
test -d "$cache_dir/mathlib/.lake/build/lib/lean" &&
  mkdir -p .lake &&
  test ! -e .lake/packages &&
  test ! -L .lake/packages &&
  ln -s "$cache_dir" .lake/packages

lake --wfail --fail-fast build AttainmentCarpet
```

## Check the theorem

After the build, run the expanded statement and axiom audit from the same directory.

```sh
lake env lean Verify.lean
```

The audit checks Theorem 1.1 with the gauge, infima, and quantifiers written out. It also checks the axiom dependencies of the full theorem, the fixed-control gap, and Ahlfors regular nonattainment. Each of the four reports should list only `propext`, `Classical.choice`, and `Quot.sound`. [Verification file](Verify.lean)

## Open in VS Code

Install the Lean 4 extension and open the `conformal-dimension-20261212` folder with **File → Open Folder**. After building, open `Verify.lean` to inspect the expanded statement and axiom output in the Lean InfoView. For the proof of the main result, open `AttainmentCarpet/ConformalDimensionTheorem.lean`. [Official Lean setup guide](https://lean-lang.org/install/)

## Proof status

The full theorem is proved in Lean. The library build and `Verify.lean` passed from a fresh copy with empty project build artifacts and compiled dependencies at the pinned revisions. All four checked declarations used only the three standard axioms listed above. [SHA-256 file manifest](SHA256SUMS)

## Correspondence with the manuscript

| Result | Lean declaration | Source |
|---|---|---|
| Full Theorem 1.1 | `AttainmentCarpet.conformal_dimension_theorem` | [ConformalDimensionTheorem.lean](AttainmentCarpet/ConformalDimensionTheorem.lean) |
| Exact definition of Theorem 1.1 | `AttainmentCarpet.conformalDimensionTheorem` | [ConformalHausdorffTarget.lean](AttainmentCarpet/ConformalHausdorffTarget.lean) |
| Fixed-control gap | `AttainmentCarpet.exists_fixedControl_hausdorffDimension_gap` | [ConformalDimensionTheorem.lean](AttainmentCarpet/ConformalDimensionTheorem.lean) |
| Ahlfors regular nonattainment | `AttainmentCarpet.nonattainment_theorem` | [Nonattainment.lean](AttainmentCarpet/Nonattainment.lean) |

### Library entry point

Use `import AttainmentCarpet` from another Lean file. The root module exposes the formalization and the main results. [AttainmentCarpet.lean](AttainmentCarpet.lean)

### Proof map

| Manuscript | Main Lean modules |
|---|---|
| Sections 1–2. The carpet, the metric gauge, and cell masses | [Target](AttainmentCarpet/Target.lean), [ConformalHausdorffTarget](AttainmentCarpet/ConformalHausdorffTarget.lean), [FixedControlCells](AttainmentCarpet/FixedControlCells.lean), [AdditiveCellMasses](AttainmentCarpet/AdditiveCellMasses.lean) |
| Section 3. Crossing energy and positive critical capacity | [SideGraph](AttainmentCarpet/SideGraph.lean), [FullRowCapacity](AttainmentCarpet/FullRowCapacity.lean), [WeightedRegularity](AttainmentCarpet/WeightedRegularity.lean), [CriticalCapacity](AttainmentCarpet/CriticalCapacity.lean) |
| Section 4. Mixed-depth covers, regular limits, and the gap | [MixedCoverCapacity](AttainmentCarpet/MixedCoverCapacity.lean), [CellCutContent](AttainmentCarpet/CellCutContent.lean), [CriticalCellExpansion](AttainmentCarpet/CriticalCellExpansion.lean), [ConformalDimensionTheorem](AttainmentCarpet/ConformalDimensionTheorem.lean) |
| Sections 5–7. Finite networks and limiting voltage profiles | [EquilibriumTiling](AttainmentCarpet/EquilibriumTiling.lean), [BufferedEstimates](AttainmentCarpet/BufferedEstimates.lean), [EquilibriumInteriorProfile](AttainmentCarpet/EquilibriumInteriorProfile.lean) |
| Sections 8–10. Inversion, comparison, and reflection | [EquilibriumChart](AttainmentCarpet/EquilibriumChart.lean), [BankComparisonLaws](AttainmentCarpet/BankComparisonLaws.lean), [BankReflectionRigidity](AttainmentCarpet/BankReflectionRigidity.lean), [Nonattainment](AttainmentCarpet/Nonattainment.lean) |

## Errata and deviations

The [comparison notes](docs/ERRATA-AND-DEVIATIONS.md) record three formalization choices and zero asserted errata for the reference manuscript. The choices concern the dimension type, the mixed-depth cover formulation, and the construction of the measure.

## Acknowledgments

The Lean formalization workflow was based on the `lean-workflow` skill from Scott Armstrong’s [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills).

## License

The Lean source and project documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [LICENSE](LICENSE).
