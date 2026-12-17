/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.IntervalMatrix4
import MpembaFourState.Mechanism

/-!
# Theorem 3 and Section 6 diagnostics: Robust four-state counterexample

This module formalizes **Theorem 3** (`thm:robust`, Section 5) and the certified Section 6
diagnostics for the robust witness (`paper/anc/robust_witness.json`):
- Energies `E = (0, 1/30, 217/500, 5)`, bath inverse temperature `β_b = 3`, initial inverse
  temperatures `β_h = 3/50 < β_c = 1/6 < β_b`, and symmetric conductances
  `(0.01646, 2.504, 2.648, 29.12, 2.928, 3.044)` with `U = τ = 1`;
- Rigorous 128-bit `DInt` enclosures of all nine nontrivial exponentials `exp(-β E_i)` via
  `Real.exp_bound` (`n = 16`) and certified squaring chains;
- Strict failure of all four AFG triplets with exact branches and certified relative margins
  `≥ 1.0423`, `≥ 1.1060 × 10⁻³`, `≥ 1.0850 × 10⁻³`, `≥ 1.1974 × 10⁻³`;
- Simplicity and exact ordering of all four eigenvalues with the claimed brackets for
  `λ_2, λ_3, λ_4`;
- Unique slow left eigenvector `ℓ` normalized by `ℓ_0 = 1` (1-based `ℓ_1 = 1`), explicit right
  eigenvector `V_2` with `ℓᵀ V_2 = 1`, all 10-digit bounds on `ℓ_1, ℓ_2, ℓ_3`, `b(β_h)`,
  `b(β_c)`, `|b(β_c)| - |b(β_h)|`, and relative gap `(|b(β_c)| - |b(β_h)|) / |b(β_h)| ∈ [0.0122123, 0.0122124]`;
- Certified Section 6 diagnostics (`theorem3_diagnostics`): ground escape rate
  `γ_1 ∈ [0.6959505683, 0.6959505684]`, `γ_1 + λ_2 ∈ [-0.5229491277, -0.5229491246] < 0`,
  and renormalized triplet `{2,3,4}` passing Eq. (2) with formal `κ < 1` and residual in
  `[3.39436930, 3.39436933]`.
-/

namespace MpembaFourState

/-- Energies `E = (0, 1/30, 217/500, 5)` of Theorem 3. -/
noncomputable def thm3Energies : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 / 30
  | 2 => 217 / 500
  | 3 => 5

theorem thm3Energies_strictMono : StrictMono thm3Energies := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i < j := hij
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [thm3Energies] <;> norm_num

/-- Inverse temperatures of Theorem 3: `β_b = 3`, `β_h = 3/50`, `β_c = 1/6`. -/
def thm3BetaB : ℝ := 3
noncomputable def thm3BetaH : ℝ := 3 / 50
noncomputable def thm3BetaC : ℝ := 1 / 6

theorem thm3_beta_order : 0 < thm3BetaH ∧ thm3BetaH < thm3BetaC ∧ thm3BetaC < thm3BetaB := by
  unfold thm3BetaH thm3BetaC thm3BetaB
  norm_num

/-- Shared symmetric conductances `(0.01646, 2.504, 2.648, 29.12, 2.928, 3.044)` of
Theorem 3 and Proposition 4. -/
noncomputable def robustConductance : Fin 4 → Fin 4 → ℝ
  | 0, 1 => 1646 / 100000 | 1, 0 => 1646 / 100000
  | 0, 2 => 2504 / 1000   | 2, 0 => 2504 / 1000
  | 0, 3 => 2648 / 1000   | 3, 0 => 2648 / 1000
  | 1, 2 => 2912 / 100    | 2, 1 => 2912 / 100
  | 1, 3 => 2928 / 1000   | 3, 1 => 2928 / 1000
  | 2, 3 => 3044 / 1000   | 3, 2 => 3044 / 1000
  | _, _ => 0

theorem robustConductance_symm (i j : Fin 4) :
    robustConductance i j = robustConductance j i := by
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;> rfl

theorem robustConductance_pos : ∀ i j : Fin 4, i ≠ j → 0 < robustConductance i j := by
  intro i j hij
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | (simp only [robustConductance]; norm_num)

/-- Interval enclosure of `robustConductance`. -/
def robustCondD : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 (DInt.ofInt 0) (DInt.ofRat 1646 100000) (DInt.ofRat 2504 1000) (DInt.ofRat 2648 1000))
    (DVec4.of4 (DInt.ofRat 1646 100000) (DInt.ofInt 0) (DInt.ofRat 2912 100) (DInt.ofRat 2928 1000))
    (DVec4.of4 (DInt.ofRat 2504 1000) (DInt.ofRat 2912 100) (DInt.ofInt 0) (DInt.ofRat 3044 1000))
    (DVec4.of4 (DInt.ofRat 2648 1000) (DInt.ofRat 2928 1000) (DInt.ofRat 3044 1000) (DInt.ofInt 0))

theorem robustCondD_mem : robustCondD.Mem robustConductance := by
  intro i j
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> rcases fin4_eq_cases j with rfl | rfl | rfl | rfl <;>
    simp only [robustCondD, DMat4.ofRows, DVec4.of4, robustConductance]
  all_goals first
    | (simpa only [Int.cast_zero] using DInt.mem_ofInt 0)
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 1646 100000 (by decide))
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 2504 1000 (by decide))
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 2648 1000 (by decide))
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 2912 100 (by decide))
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 2928 1000 (by decide))
    | (simpa only [Int.cast_ofNat, Nat.cast_ofNat] using DInt.mem_ofRat 3044 1000 (by decide))

/-- Generator `M` of Theorem 3 (`U = τ = 1`). -/
noncomputable def thm3Generator : Fin 4 → Fin 4 → ℝ :=
  reversibleGenerator (boltzmannWeight thm3Energies thm3BetaB) robustConductance 1

theorem thm3_generator_properties :
    IsColumnConservative thm3Generator ∧
    HasPosOffDiag thm3Generator ∧
    SatisfiesDetailedBalance thm3Generator (boltzmannWeight thm3Energies thm3BetaB) ∧
    SatisfiesDetailedBalance thm3Generator (thermalDist thm3Energies thm3BetaB) := by
  have hcons := reversibleGenerator_isColumnConservative
    (boltzmannWeight thm3Energies thm3BetaB) robustConductance 1
  have hpos := reversibleGenerator_hasPosOffDiag
    (boltzmannWeight thm3Energies thm3BetaB) robustConductance 1
    (fun i => boltzmannWeight_pos _ _ i) robustConductance_pos (by norm_num)
  have hdb := reversibleGenerator_detailedBalance
    (boltzmannWeight thm3Energies thm3BetaB) robustConductance robustConductance_symm 1
  have hdb_pi := detailedBalance_thermalDist_of_weights _ thm3Energies thm3BetaB hdb
  exact ⟨hcons, hpos, hdb, hdb_pi⟩

/-! ### Certified exponential checkpoints for Theorem 3 -/

private def thm3Q1Base : DInt :=
  ⟨307900218287906978086884547970370313866, 307900218287906978086884547973826354083⟩

private def thm3Q2Base : DInt :=
  ⟨313688596801541505893416208224010462398, 313688596801541505893416208224138234155⟩

private def thm3Q2Chain : List DInt :=
  [ ⟨289173184769173044439214206514780136130, 289173184769173044439214206515015708391⟩,
    ⟨245740417131208294945514748200172060001, 245740417131208294945514748200572440319⟩,
    ⟨177465418376647591333253023282252633867, 177465418376647591333253023282830916118⟩,
    ⟨92552473419570134146791252505739142063, 92552473419570134146791252506342318200⟩ ]

private def thm3Q3Base : DInt :=
  ⟨302653402274127597921338261118025814601, 302653402274127597921338261161745740402⟩

private def thm3Q3Chain : List DInt :=
  [ ⟨269185508308713287401658575913865772617, 269185508308713287401658575991636386538⟩,
    ⟨212943263969525555613023379664648921334, 212943263969525555613023379787692159980⟩,
    ⟨133256489545138562836979274433125768429, 133256489545138562836979274587122750899⟩,
    ⟨52183991097074300121604013726054810030, 52183991097074300121604013846666979684⟩,
    ⟨8002674224527871400902785670603599901, 8002674224527871400902785707596550459⟩,
    ⟨188204858580881251441760403469759504, 188204858580881251441760405209741124⟩,
    ⟨104093165666968799599694526448319, 104093165666968799599694528373034⟩ ]

private def thm3QLit : DVec4 :=
  DVec4.of4 (DInt.ofInt 1) thm3Q1Base
    (DInt.chainLast thm3Q2Base thm3Q2Chain) (DInt.chainLast thm3Q3Base thm3Q3Chain)

private def thm3Wh1Base : DInt :=
  ⟨339602482298347370051678295312606775285, 339602482298347370051678295312606775302⟩

private def thm3Wh2Base : DInt :=
  ⟨331535788769406952213022848099629495525, 331535788769406952213022848099629495542⟩

private def thm3Wh3Base : DInt :=
  ⟨315694749423363292307228066407593626434, 315694749423363292307228066407628264943⟩

private def thm3Wh3Chain : List DInt :=
  [ ⟨292883747445649973630230705657630933074, 292883747445649973630230705657695204377⟩,
    ⟨252087377591733082269999339811480076357, 252087377591733082269999339811590714004⟩ ]

private def thm3Wc1Base : DInt :=
  ⟨338397150886942970372655621589531561005, 338397150886942970372655621589531561022⟩

private def thm3Wc2Base : DInt :=
  ⟨316537725557129262316234517687005983274, 316537725557129262316234517687025391901⟩

private def thm3Wc3Base : DInt :=
  ⟨306619969748375615463212478816996389279, 306619969748375615463212478823637474572⟩

private def thm3Wc3Chain : List DInt :=
  [ ⟨276287621657276474398429292360855226793, 276287621657276474398429292372823460059⟩,
    ⟨224327962015058105254896925219992878486, 224327962015058105254896925239427765662⟩,
    ⟨147886107050388111890838398384404038406, 147886107050388111890838398410028572947⟩ ]

private def thm3MLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨-236819706674325250896256755926641478357, -236819706674325250896256755925069142238⟩
               ⟨5601047759518647108607146038326904760, 5601047759518647108607146038326904761⟩
               ⟨852067046770029912512290017009147601485, 852067046770029912512290017009147601486⟩
               ⟨901067707606645051251015960479322223935, 901067707606645051251015960479322223936⟩)
    (DVec4.of4 ⟨5068037593018948859310119659592295365, 5068037593018948859310119659649181789⟩
               ⟨-2700729378522190026347813646928594286990, -2700729378522190026347813646911024162312⟩
               ⟨8966054356543851201890078036897183539777, 8966054356543851201890078036997823430898⟩
               ⟨901531839146991631838397956457244278999, 901531839146991631838397956467363564756⟩)
    (DVec4.of4 ⟨231751393442603615903565296274370811725, 231751393442603615903565296275881164773⟩
               ⟨2695128025977882306354561272967123816874, 2695128025977882306354561272984688305985⟩
               ⟨-9818121720173477404655394035477115399900, -9818121720173477404655394035376469649945⟩
               ⟨281729729089171488342832572627469948439, 281729729089171488342832572629306016602⟩)
    (DVec4.of4 ⟨275638702686133381339991106035148, 275638702686133381339991111131795⟩
               ⟨304784789072884645227905573440678, 304784789072884645227905579076244⟩
               ⟨316859596290253025981470138508683, 316859596290253025981470144367516⟩
               ⟨-2084329275842808171432246489575991805294, -2084329275842808171432246489564036451373⟩)

private def thm3C2Lit : DInt :=
  ⟨14840000081212800853331710927776599405868, 14840000081212800853331710927908342970541⟩

private def thm3C1Lit : DInt :=
  ⟨93174552925908746889322157137533824760485, 93174552925908746889322157141425295881148⟩

private def thm3C0Lit : DInt :=
  ⟨92138632362153141554495041586372176290992, 92138632362153141554495041610410486587832⟩

private def thm3Mu2D : DInt :=
  DInt.ofRatInterval (-1218899696) 1000000000 (-1218899693) 1000000000

private def thm3BLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨177950365898919997491142269815936313033, 177950366919767098253957660207632471449⟩
               ⟨5068037593018948859310119659592295365, 5068037593018948859310119659649181789⟩
               ⟨231751393442603615903565296274370811725, 231751393442603615903565296275881164773⟩
               ⟨275638702686133381339991106035148, 275638702686133381339991111131795⟩)
    (DVec4.of4 ⟨5601047759518647108607146038326904760, 5601047759518647108607146038326904761⟩
               ⟨-2285959305948944777960414621186016495600, -2285959304928097677197599230778322548625⟩
               ⟨2695128025977882306354561272967123816874, 2695128025977882306354561272984688305985⟩
               ⟨304784789072884645227905573440678, 304784789072884645227905579076244⟩)
    (DVec4.of4 ⟨852067046770029912512290017009147601485, 852067046770029912512290017009147601486⟩
               ⟨8966054356543851201890078036897183539777, 8966054356543851201890078036997823430898⟩
               ⟨-9403351647600232156267995009734537608510, -9403351646579385055505179619243768036258⟩
               ⟨316859596290253025981470138508683, 316859596290253025981470144367516⟩)
    (DVec4.of4 ⟨901067707606645051251015960479322223935, 901067707606645051251015960479322223936⟩
               ⟨901531839146991631838397956457244278999, 901531839146991631838397956467363564756⟩
               ⟨281729729089171488342832572627469948439, 281729729089171488342832572629306016602⟩
               ⟨-1669559203269562923044847463833414013904, -1669559202248715822282032073431334837686⟩)

private def thm3DenLit : DInt :=
  ⟨38483052607333569505493246313592576409289, 38483053181941719454906701606388323561486⟩

private def thm3EllLit : DVec4 :=
  DVec4.of4
    ⟨340282366920938463463374607431768211456, 340282366920938463463374607431768211456⟩
    ⟨-299498362794922778037365535355879779552, -299498358139118853746689477090120884835⟩
    ⟨-254736322101000501436077325555542930678, -254736318030758836864097650049436435154⟩
    ⟨-21057444851324888708774041949357459588, -21057443696695407713216475092683733694⟩

private def thm3PhLit : DVec4 :=
  DVec4.of4
    ⟨91643335704620783708267557073808275916, 91643335704620783708267557073816300564⟩
    ⟨91460232197752908236648033590807266919, 91460232197752908236648033590815275539⟩
    ⟨89287746124530257500891022635277531604, 89287746124530257500891022635285349993⟩
    ⟨67891052894034514017567994131845340564, 67891052894034514017567994131881081811⟩

private def thm3PcLit : DVec4 :=
  DVec4.of4
    ⟨101296255666854490068925261671793915308, 101296255666854490068925261674066356751⟩
    ⟨100735059013925277361092447140103457512, 100735059013925277361092447142363309290⟩
    ⟨94227880998868764316209427312363398691, 94227880998868764316209427314483048539⟩
    ⟨44023171241289931717147471299873675521, 44023171241289931717147471308489261300⟩

private theorem thm3QLit_mem : thm3QLit.Mem (boltzmannWeight thm3Energies thm3BetaB) := by
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simp only [thm3QLit, DVec4.of4, boltzmannWeight, thm3Energies, mul_zero, Real.exp_zero]
    simpa only [Int.cast_one] using DInt.mem_ofInt 1
  · have heq : boltzmannWeight thm3Energies thm3BetaB 1 =
        Real.exp (-(((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) := by
      unfold boltzmannWeight thm3Energies thm3BetaB; congr 1; norm_num
    rw [heq]
    exact DInt.mem_exp_of_sqChain 1 10 16 thm3Q1Base [] (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · have heq : boltzmannWeight thm3Energies thm3BetaB 2 =
        Real.exp (-(((651 : ℕ) : ℝ) / ((500 : ℕ) : ℝ))) := by
      unfold boltzmannWeight thm3Energies thm3BetaB; congr 1; norm_num
    rw [heq]
    exact DInt.mem_exp_of_sqChain 651 500 16 thm3Q2Base thm3Q2Chain (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · have heq : boltzmannWeight thm3Energies thm3BetaB 3 =
        Real.exp (-(((15 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) := by
      unfold boltzmannWeight thm3Energies thm3BetaB; congr 1; norm_num
    rw [heq]
    exact DInt.mem_exp_of_sqChain 15 1 16 thm3Q3Base thm3Q3Chain (by decide) (by decide)
      (by decide) (by decide) (by decide)

private theorem thm3MLit_mem : thm3MLit.Mem thm3Generator :=
  DMat4.mem_of_subset (DMat4.mem_fromConductances thm3QLit_mem robustCondD_mem) (by decide)

private theorem thm3PhLit_mem : thm3PhLit.Mem (thermalDist thm3Energies thm3BetaH) := by
  let whD : DVec4 :=
    DVec4.of4 (DInt.ofInt 1) thm3Wh1Base thm3Wh2Base (DInt.chainLast thm3Wh3Base thm3Wh3Chain)
  have hwh : whD.Mem (boltzmannWeight thm3Energies thm3BetaH) := by
    intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp only [whD, DVec4.of4, boltzmannWeight, thm3Energies, mul_zero, Real.exp_zero]
      simpa only [Int.cast_one] using DInt.mem_ofInt 1
    · have heq : boltzmannWeight thm3Energies thm3BetaH 1 =
          Real.exp (-(((1 : ℕ) : ℝ) / ((500 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaH; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 1 500 16 thm3Wh1Base [] (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · have heq : boltzmannWeight thm3Energies thm3BetaH 2 =
          Real.exp (-(((651 : ℕ) : ℝ) / ((25000 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaH; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 651 25000 16 thm3Wh2Base [] (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · have heq : boltzmannWeight thm3Energies thm3BetaH 3 =
          Real.exp (-(((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaH; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 3 10 16 thm3Wh3Base thm3Wh3Chain (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have hZ : whD.sum4.Mem (partitionFn thm3Energies thm3BetaH) := DVec4.mem_sum4 hwh
  have hZpos : 0 < whD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwh hZ hZpos) (by decide)

private theorem thm3PcLit_mem : thm3PcLit.Mem (thermalDist thm3Energies thm3BetaC) := by
  let wcD : DVec4 :=
    DVec4.of4 (DInt.ofInt 1) thm3Wc1Base thm3Wc2Base (DInt.chainLast thm3Wc3Base thm3Wc3Chain)
  have hwc : wcD.Mem (boltzmannWeight thm3Energies thm3BetaC) := by
    intro i
    rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · simp only [wcD, DVec4.of4, boltzmannWeight, thm3Energies, mul_zero, Real.exp_zero]
      simpa only [Int.cast_one] using DInt.mem_ofInt 1
    · have heq : boltzmannWeight thm3Energies thm3BetaC 1 =
          Real.exp (-(((1 : ℕ) : ℝ) / ((180 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaC; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 1 180 16 thm3Wc1Base [] (by decide) (by decide) (by decide)
        (by decide) (by decide)
    · have heq : boltzmannWeight thm3Energies thm3BetaC 2 =
          Real.exp (-(((217 : ℕ) : ℝ) / ((3000 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaC; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 217 3000 16 thm3Wc2Base [] (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · have heq : boltzmannWeight thm3Energies thm3BetaC 3 =
          Real.exp (-(((5 : ℕ) : ℝ) / ((6 : ℕ) : ℝ))) := by
        unfold boltzmannWeight thm3Energies thm3BetaC; congr 1; norm_num
      rw [heq]
      exact DInt.mem_exp_of_sqChain 5 6 16 thm3Wc3Base thm3Wc3Chain (by decide) (by decide)
        (by decide) (by decide) (by decide)
  have hZ : wcD.sum4.Mem (partitionFn thm3Energies thm3BetaC) := DVec4.mem_sum4 hwc
  have hZpos : 0 < wcD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwc hZ hZpos) (by decide)

theorem thm3_spectrum :
    ∃ lam2 lam3 lam4 : ℝ,
      ((-1218899696 : ℝ) / 1000000000 < lam2 ∧ lam2 < (-1218899693 : ℝ) / 1000000000) ∧
      ((-6125294088 : ℝ) / 1000000000 < lam3 ∧ lam3 < (-6125294085 : ℝ) / 1000000000) ∧
      ((-36266646875 : ℝ) / 1000000000 < lam4 ∧ lam4 < (-36266646872 : ℝ) / 1000000000) ∧
      (lam4 < lam3 ∧ lam3 < lam2 ∧ lam2 < 0) ∧
      (∀ z : ℝ, charPoly4 thm3Generator z = z * (z - lam2) * (z - lam3) * (z - lam4)) ∧
      (∀ z : ℝ, charPoly4 thm3Generator z = 0 ↔ z = 0 ∨ z = lam2 ∨ z = lam3 ∨ z = lam4) := by
  have hM := thm3MLit_mem
  have hc2 : thm3C2Lit.Mem (charCubicC2 thm3Generator) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC2 hM) (by decide)
  have hc1 : thm3C1Lit.Mem (charCubicC1 thm3Generator) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC1 hM) (by decide)
  have hc0 : thm3C0Lit.Mem (charCubicC0 thm3Generator) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC0 hM) (by decide)
  have hfa2 : charCubic thm3Generator ((-1218899696 : ℝ) / 1000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-1218899696) 1000000000 (by decide))) (by decide)
  have hfb2 : 0 < charCubic thm3Generator ((-1218899693 : ℝ) / 1000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-1218899693) 1000000000 (by decide))) (by decide)
  have hfa3 : 0 < charCubic thm3Generator ((-6125294088 : ℝ) / 1000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-6125294088) 1000000000 (by decide))) (by decide)
  have hfb3 : charCubic thm3Generator ((-6125294085 : ℝ) / 1000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-6125294085) 1000000000 (by decide))) (by decide)
  have hfa4 : charCubic thm3Generator ((-36266646875 : ℝ) / 1000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-36266646875) 1000000000 (by decide))) (by decide)
  have hfb4 : 0 < charCubic thm3Generator ((-36266646872 : ℝ) / 1000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-36266646872) 1000000000 (by decide))) (by decide)
  exact four_state_spectrum_of_brackets thm3Generator thm3_generator_properties.1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hfa2 hfb2 hfa3 hfb3 hfa4 hfb4

/-- **Theorem 3** (`thm:robust`) of the manuscript: all four triplets strictly fail Eqs. (1)–(2)
with the claimed branches and relative margin lower bounds, all three nonzero eigenvalues are
simple and bracketed, and the unique slow left eigenvector normalized by `ℓ_0 = 1` (1-based
`ℓ_1 = 1`) satisfies every claimed component, amplitude, absolute-gap, and relative-gap bound,
giving a direct Mpemba effect `|b(β_h)| < |b(β_c)|` (invariant under rescaling of `ℓ`). -/
theorem theorem3_robust :
    let E := thm3Energies
    let β_b := thm3BetaB
    let β_h := thm3BetaH
    let β_c := thm3BetaC
    let M := thm3Generator
    -- (0) Generator validity and temperature ordering
    (0 < β_h ∧ β_h < β_c ∧ β_c < β_b) ∧
    IsColumnConservative M ∧ HasPosOffDiag M ∧
    SatisfiesDetailedBalance M (boltzmannWeight E β_b) ∧
    -- (1) All four triplets fail strictly with certified relative margin lower bounds
    (∀ i j k : Fin 4, i < j → j < k → TripletFailsStrictly M E β_b i j k) ∧
    ((10423 : ℝ) / 10000 ≤ tripletRelativeMargin M E β_b 0 1 2 ∧
     (11060 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 0 1 3 ∧
     (10850 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 0 2 3 ∧
     (11974 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 1 2 3) ∧
    -- (2)-(3) Simple nonzero spectrum, slow mode, and exact eigenvector/amplitude bounds
    ∃ lam2 lam3 lam4 : ℝ,
      ((-1218899696 : ℝ) / 1000000000 < lam2 ∧ lam2 < (-1218899693 : ℝ) / 1000000000) ∧
      ((-6125294088 : ℝ) / 1000000000 < lam3 ∧ lam3 < (-6125294085 : ℝ) / 1000000000) ∧
      ((-36266646875 : ℝ) / 1000000000 < lam4 ∧ lam4 < (-36266646872 : ℝ) / 1000000000) ∧
      (∀ z : ℝ, charPoly4 M z = z * (z - lam2) * (z - lam3) * (z - lam4)) ∧
      ∃ ell V2 : Fin 4 → ℝ,
        IsLeftEigenvector M lam2 ell ∧ ell 0 = 1 ∧
        IsRightEigenvector M lam2 V2 ∧ dot ell V2 = 1 ∧
        ((-8801465839 : ℝ) / 10000000000 ≤ ell 1 ∧ ell 1 ≤ (-8801465701 : ℝ) / 10000000000) ∧
        ((-7486027690 : ℝ) / 10000000000 ≤ ell 2 ∧ ell 2 ≤ (-7486027569 : ℝ) / 10000000000) ∧
        ((-618822687 : ℝ) / 10000000000 ≤ ell 3 ∧ ell 3 ≤ (-618822652 : ℝ) / 10000000000) ∧
        ((-1760225842 : ℝ) / 10000000000 ≤ modeAmplitude E ell β_h ∧
          modeAmplitude E ell β_h ≤ (-1760225766 : ℝ) / 10000000000) ∧
        ((-1781722318 : ℝ) / 10000000000 ≤ modeAmplitude E ell β_c ∧
          modeAmplitude E ell β_c ≤ (-1781722239 : ℝ) / 10000000000) ∧
        ((21496470 : ℝ) / 10000000000 ≤ |modeAmplitude E ell β_c| - |modeAmplitude E ell β_h| ∧
          |modeAmplitude E ell β_c| - |modeAmplitude E ell β_h| ≤ (21496478 : ℝ) / 10000000000) ∧
        ((122123 : ℝ) / 10000000 ≤
            (|modeAmplitude E ell β_c| - |modeAmplitude E ell β_h|) / |modeAmplitude E ell β_h| ∧
          (|modeAmplitude E ell β_c| - |modeAmplitude E ell β_h|) / |modeAmplitude E ell β_h| ≤
            (122124 : ℝ) / 10000000) ∧
        (|modeAmplitude E ell β_h| < |modeAmplitude E ell β_c|) ∧
        (∀ ell' : Fin 4 → ℝ, IsLeftEigenvector M lam2 ell' →
          |modeAmplitude E ell' β_h| < |modeAmplitude E ell' β_c|) := by
  dsimp only
  have hprops := thm3_generator_properties
  have hM := thm3MLit_mem
  have hq := thm3QLit_mem
  have ht012 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000)
    (by decide : checkTripletFail1 thm3MLit thm3QLit 0 1 2 10423 10000 = true)
  have ht013 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail1 thm3MLit thm3QLit 0 1 3 11060 10000000 = true)
  have ht023 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail1 thm3MLit thm3QLit 0 2 3 10850 10000000 = true)
  have ht123 := triplet_fails_branch2_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail2 thm3MLit thm3QLit 1 2 3 11974 10000000 = true)
  have htrip : ∀ i j k : Fin 4, i < j → j < k →
      TripletFailsStrictly thm3Generator thm3Energies thm3BetaB i j k :=
    forall_fin4_triple ht012.2.2.1 ht013.2.2.1 ht023.2.2.1 ht123.2.2.1
  have hmar012 : (10423 : ℝ) / 10000 ≤ tripletRelativeMargin thm3Generator thm3Energies thm3BetaB 0 1 2 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht012.2.2.2
  have hmar013 : (11060 : ℝ) / 10000000 ≤ tripletRelativeMargin thm3Generator thm3Energies thm3BetaB 0 1 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht013.2.2.2
  have hmar023 : (10850 : ℝ) / 10000000 ≤ tripletRelativeMargin thm3Generator thm3Energies thm3BetaB 0 2 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht023.2.2.2
  have hmar123 : (11974 : ℝ) / 10000000 ≤ tripletRelativeMargin thm3Generator thm3Energies thm3BetaB 1 2 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht123.2.2.2
  obtain ⟨lam2, lam3, lam4, hl2, hl3, hl4, _, hfac, _⟩ := thm3_spectrum
  have hchar : charPoly4 thm3Generator lam2 = 0 := by rw [hfac lam2]; ring
  have hl2_mem : thm3Mu2D.Mem lam2 :=
    DInt.mem_ofRatInterval (by decide) (by decide)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.1)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.2)
  have hB_mem : thm3BLit.Mem (leftEigenMatrix thm3Generator lam2) :=
    DMat4.mem_of_subset (DMat4.mem_leftEigen hM hl2_mem) (by decide)
  have hden_mem : thm3DenLit.Mem (minor3 (leftEigenMatrix thm3Generator lam2) 0 0) :=
    DInt.mem_of_subset (DMat4.mem_minor3 hB_mem 0 0) (by decide)
  have hden_ne : minor3 (leftEigenMatrix thm3Generator lam2) 0 0 ≠ 0 :=
    ne_of_gt (DInt.mem_pos hden_mem (by decide))
  obtain ⟨hell, hell0, huniq⟩ := leftEigenvector_cramer0 thm3Generator lam2 hchar hden_ne
  let ell := cramerSolve0 (leftEigenMatrix thm3Generator lam2)
  obtain ⟨V2, hV2, hdot1⟩ :=
    rightEigenvector_of_leftEigenvector thm3Generator
      (thermalDist thm3Energies thm3BetaB) ell lam2
      (fun i => thermalDist_pos (by decide) _ _ i) hprops.2.2.2 hell
  have hell_mem : thm3EllLit.Mem ell :=
    DVec4.mem_of_subset (DMat4.mem_cramer0 hB_mem hden_mem (by decide)) (by decide)
  have hph_mem := thm3PhLit_mem
  have hpc_mem := thm3PcLit_mem
  let bhD : DInt := thm3EllLit.dot thm3PhLit
  let bcD : DInt := thm3EllLit.dot thm3PcLit
  let gapD : DInt := (thm3EllLit.dot (thm3PcLit.sub thm3PhLit)).neg
  let relD : DInt := gapD.div bhD.neg
  have hbh_mem : bhD.Mem (modeAmplitude thm3Energies ell thm3BetaH) :=
    DVec4.mem_dot hell_mem hph_mem
  have hbc_mem : bcD.Mem (modeAmplitude thm3Energies ell thm3BetaC) :=
    DVec4.mem_dot hell_mem hpc_mem
  have hbh_neg : modeAmplitude thm3Energies ell thm3BetaH < 0 :=
    DInt.mem_neg_of_isNeg hbh_mem (by decide)
  have hbc_neg : modeAmplitude thm3Energies ell thm3BetaC < 0 :=
    DInt.mem_neg_of_isNeg hbc_mem (by decide)
  have hgap_eq : |modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH| =
      -(dot ell (fun i => thermalDist thm3Energies thm3BetaC i -
        thermalDist thm3Energies thm3BetaH i)) := by
    rw [abs_of_neg hbc_neg, abs_of_neg hbh_neg]
    unfold modeAmplitude dot
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    ring
  have hgap_mem : gapD.Mem
      (|modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH|) := by
    rw [hgap_eq]
    exact DInt.mem_neg (DVec4.mem_dot hell_mem (DVec4.mem_sub hpc_mem hph_mem))
  have habs_bh_mem : bhD.neg.Mem |modeAmplitude thm3Energies ell thm3BetaH| := by
    rw [abs_of_neg hbh_neg]
    exact DInt.mem_neg hbh_mem
  have hrel_mem : relD.Mem
      ((|modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH|) /
        |modeAmplitude thm3Energies ell thm3BetaH|) :=
    DInt.mem_div_pos hgap_mem habs_bh_mem (by decide)
  have hell1_lo : (-8801465839 : ℝ) / 10000000000 ≤ ell 1 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat (hell_mem 1) (by decide) (by decide : (thm3EllLit 1).geRat (-8801465839) 10000000000 = true)
  have hell1_hi : ell 1 ≤ (-8801465701 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat (hell_mem 1) (by decide) (by decide : (thm3EllLit 1).leRat (-8801465701) 10000000000 = true)
  have hell2_lo : (-7486027690 : ℝ) / 10000000000 ≤ ell 2 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat (hell_mem 2) (by decide) (by decide : (thm3EllLit 2).geRat (-7486027690) 10000000000 = true)
  have hell2_hi : ell 2 ≤ (-7486027569 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat (hell_mem 2) (by decide) (by decide : (thm3EllLit 2).leRat (-7486027569) 10000000000 = true)
  have hell3_lo : (-618822687 : ℝ) / 10000000000 ≤ ell 3 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat (hell_mem 3) (by decide) (by decide : (thm3EllLit 3).geRat (-618822687) 10000000000 = true)
  have hell3_hi : ell 3 ≤ (-618822652 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat (hell_mem 3) (by decide) (by decide : (thm3EllLit 3).leRat (-618822652) 10000000000 = true)
  have hbh_lo : (-1760225842 : ℝ) / 10000000000 ≤ modeAmplitude thm3Energies ell thm3BetaH := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbh_mem (by decide) (by decide : bhD.geRat (-1760225842) 10000000000 = true)
  have hbh_hi : modeAmplitude thm3Energies ell thm3BetaH ≤ (-1760225766 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbh_mem (by decide) (by decide : bhD.leRat (-1760225766) 10000000000 = true)
  have hbc_lo : (-1781722318 : ℝ) / 10000000000 ≤ modeAmplitude thm3Energies ell thm3BetaC := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbc_mem (by decide) (by decide : bcD.geRat (-1781722318) 10000000000 = true)
  have hbc_hi : modeAmplitude thm3Energies ell thm3BetaC ≤ (-1781722239 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbc_mem (by decide) (by decide : bcD.leRat (-1781722239) 10000000000 = true)
  have hgap_lo : (21496470 : ℝ) / 10000000000 ≤
      |modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH| := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hgap_mem (by decide) (by decide : gapD.geRat 21496470 10000000000 = true)
  have hgap_hi :
      |modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH| ≤
      (21496478 : ℝ) / 10000000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hgap_mem (by decide) (by decide : gapD.leRat 21496478 10000000000 = true)
  have hrel_lo : (122123 : ℝ) / 10000000 ≤
      (|modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH|) /
        |modeAmplitude thm3Energies ell thm3BetaH| := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hrel_mem (by decide) (by decide : relD.geRat 122123 10000000 = true)
  have hrel_hi :
      (|modeAmplitude thm3Energies ell thm3BetaC| - |modeAmplitude thm3Energies ell thm3BetaH|) /
        |modeAmplitude thm3Energies ell thm3BetaH| ≤ (122124 : ℝ) / 10000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hrel_mem (by decide) (by decide : relD.leRat 122124 10000000 = true)
  have habs_lt : |modeAmplitude thm3Energies ell thm3BetaH| <
      |modeAmplitude thm3Energies ell thm3BetaC| := by linarith
  refine ⟨thm3_beta_order, hprops.1, hprops.2.1, hprops.2.2.1,
    htrip, ⟨hmar012, hmar013, hmar023, hmar123⟩,
    lam2, lam3, lam4, hl2, hl3, hl4, hfac, ell, V2, hell, hell0, hV2, hdot1,
    ⟨hell1_lo, hell1_hi⟩, ⟨hell2_lo, hell2_hi⟩, ⟨hell3_lo, hell3_hi⟩,
    ⟨hbh_lo, hbh_hi⟩, ⟨hbc_lo, hbc_hi⟩, ⟨hgap_lo, hgap_hi⟩, ⟨hrel_lo, hrel_hi⟩, habs_lt, ?_⟩
  intro ell' hell'
  obtain ⟨hc_ne, hscale⟩ := huniq ell' hell'
  exact directMpemba_of_scale thm3Energies ell ell' (ell' 0) thm3BetaH thm3BetaC hc_ne hscale habs_lt

/-- Certified Section 6 mechanism diagnostics for Theorem 3:
- ground-level escape rate `γ_1 ∈ [0.6959505683, 0.6959505684]`;
- `γ_1 + λ_2 ∈ [-0.5229491277, -0.5229491246] < 0` (so Lemma 6 applies with `γ_1 + λ_2 ≠ 0`);
- with the `λ_2`-renormalized rates `ã_{ij} = effectiveRate M λ_2 0 i j`, the triplet `{2,3,4}`
  (0-indexed `1, 2, 3`) has formal `κ < 1` and Eq. (2) residual in `[3.39436930, 3.39436933] > 0`. -/
theorem theorem3_diagnostics :
    ∃ lam2 : ℝ,
      ((-1218899696 : ℝ) / 1000000000 < lam2 ∧ lam2 < (-1218899693 : ℝ) / 1000000000) ∧
      charPoly4 thm3Generator lam2 = 0 ∧
      ((6959505683 : ℝ) / 10000000000 ≤ escapeRate thm3Generator 0 ∧
        escapeRate thm3Generator 0 ≤ (6959505684 : ℝ) / 10000000000) ∧
      ((-5229491277 : ℝ) / 10000000000 ≤ escapeRate thm3Generator 0 + lam2 ∧
        escapeRate thm3Generator 0 + lam2 ≤ (-5229491246 : ℝ) / 10000000000) ∧
      let Mren : Fin 4 → Fin 4 → ℝ := fun i j => effectiveRate thm3Generator lam2 0 i j
      tripletKappa Mren thm3Energies thm3BetaB 1 2 3 < 1 ∧
      ((339436930 : ℝ) / 100000000 ≤ tripletResidual2 Mren thm3Energies thm3BetaB 1 2 3 ∧
        tripletResidual2 Mren thm3Energies thm3BetaB 1 2 3 ≤ (339436933 : ℝ) / 100000000) := by
  obtain ⟨lam2, _, _, hl2, _, _, _, hfac, _⟩ := thm3_spectrum
  have hchar : charPoly4 thm3Generator lam2 = 0 := by rw [hfac lam2]; ring
  have hM := thm3MLit_mem
  have hq := thm3QLit_mem
  have hl2_mem : thm3Mu2D.Mem lam2 :=
    DInt.mem_ofRatInterval (by decide) (by decide)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.1)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.2)
  have hg1_eq : escapeRate thm3Generator 0 = -(thm3Generator 0 0) :=
    escapeRate_eq_neg_diag thm3Generator thm3_generator_properties.1 0
  let g1D : DInt := (thm3MLit 0 0).neg
  let gpD : DInt := g1D.add thm3Mu2D
  have hg1_mem : g1D.Mem (escapeRate thm3Generator 0) := by
    rw [hg1_eq]
    exact DInt.mem_neg (hM 0 0)
  have hgp_mem : gpD.Mem (escapeRate thm3Generator 0 + lam2) :=
    DInt.mem_add hg1_mem hl2_mem
  have hgp_neg : gpD.hi < 0 := DInt.hi_neg_of_isNeg (by decide)
  let renD : Fin 4 → Fin 4 → DInt := fun i j =>
    (thm3MLit i j).add (((thm3MLit i 0).mul (thm3MLit 0 j)).div gpD)
  have hren_mem : ∀ i j : Fin 4,
      (renD i j).Mem (effectiveRate thm3Generator lam2 0 i j) := fun i j =>
    DInt.mem_add (hM i j) (DInt.mem_div_neg (DInt.mem_mul (hM i 0) (hM 0 j)) hgp_mem hgp_neg)
  let srD : DInt := (thm3QLit 2).div (thm3QLit 1)
  let xrD : DInt := renD 1 2
  let yrD : DInt := renD 1 3
  let zrD : DInt := renD 2 3
  let kdenD : DInt := xrD.mul ((DInt.ofInt 1).add srD)
  let krD : DInt := (yrD.add zrD).div kdenD
  let r2rD : DInt := (yrD.mul srD).sub zrD
  have hsr_mem : srD.Mem (tripletS thm3Energies thm3BetaB 1 2) := by
    rw [tripletS_eq_ratio]
    exact DInt.mem_div_pos (hq 2) (hq 1) (by decide)
  have h1sr_mem : ((DInt.ofInt 1).add srD).Mem (1 + tripletS thm3Energies thm3BetaB 1 2) := by
    simpa only [Int.cast_one] using DInt.mem_add (DInt.mem_ofInt 1) hsr_mem
  have hkden_mem : kdenD.Mem
      (effectiveRate thm3Generator lam2 0 1 2 * (1 + tripletS thm3Energies thm3BetaB 1 2)) :=
    DInt.mem_mul (hren_mem 1 2) h1sr_mem
  have hkr_mem : krD.Mem
      (tripletKappa (fun i j => effectiveRate thm3Generator lam2 0 i j) thm3Energies thm3BetaB 1 2 3) :=
    DInt.mem_div_pos (DInt.mem_add (hren_mem 1 3) (hren_mem 2 3)) hkden_mem (by decide)
  have hr2r_mem : r2rD.Mem
      (tripletResidual2 (fun i j => effectiveRate thm3Generator lam2 0 i j) thm3Energies thm3BetaB 1 2 3) :=
    DInt.mem_sub (DInt.mem_mul (hren_mem 1 3) hsr_mem) (hren_mem 2 3)
  refine ⟨lam2, hl2, hchar, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hg1_mem (by decide) (by decide : g1D.geRat 6959505683 10000000000 = true)
  · simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hg1_mem (by decide) (by decide : g1D.leRat 6959505684 10000000000 = true)
  · simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hgp_mem (by decide) (by decide : gpD.geRat (-5229491277) 10000000000 = true)
  · simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hgp_mem (by decide) (by decide : gpD.leRat (-5229491246) 10000000000 = true)
  · have h := DInt.mem_ltRat hkr_mem (by decide) (by decide : krD.ltRat 1 1 = true)
    simpa only [Int.cast_one, Nat.cast_one, div_one] using h
  · simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hr2r_mem (by decide) (by decide : r2rD.geRat 339436930 100000000 = true)
  · simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hr2r_mem (by decide) (by decide : r2rD.leRat 339436933 100000000 = true)

end MpembaFourState
