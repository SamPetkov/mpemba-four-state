/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under CC BY 4.0 / MIT compatible terms as part of `SamPetkov/mpemba-four-state`.
Author: Samuil Petkov
-/
import MpembaFourState.Theorem3
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Proposition 4: Exactly rational variant of the robust witness

This module formalizes **Proposition 4** (`prop:rational`, Section 5; `paper/anc/rational_witness.json`)
for every energy unit `U > 0` (`τ = 1`):
- Energies `E = U (0, 1, 13, 150)`, inverse temperatures defined by
  `exp(-β_b U) = 19/21`, `exp(-β_h U) = 499/500`, `exp(-β_c U) = 179/180`
  (so `0 < β_h < β_c < β_b`), and the symmetric conductances of Theorem 3;
- Strict failure of all four AFG triplets on the same branches as Theorem 3, with certified
  relative margin lower bounds `≥ 1.0425`, `≥ 1.0231 × 10⁻³`, `≥ 1.1358 × 10⁻³`, `≥ 1.1986 × 10⁻³`;
- Simplicity and exact ordering of all four eigenvalues with the claimed brackets for
  `λ_2, λ_3, λ_4`;
- Unique slow left eigenvector `ℓ` normalized by `ℓ_0 = 1` (1-based `ℓ_1 = 1`), explicit right
  eigenvector `V_2` with `ℓᵀ V_2 = 1`, certified 10-digit bounds on `b(β_h)`, `b(β_c)`,
  `|b(β_c)| - |b(β_h)| ∈ [0.0021536654, 0.0021536656]`, and relative gap
  `(|b(β_c)| - |b(β_h)|) / |b(β_h)| ∈ [0.0122379, 0.0122380]`, establishing `|b(β_h)| < |b(β_c)|`.
-/

namespace MpembaFourState

/-- Energy levels `E = U (0, 1, 13, 150)` of Proposition 4. -/
def prop4Energies (U : ℝ) : Fin 4 → ℝ
  | 0 => 0
  | 1 => U
  | 2 => 13 * U
  | 3 => 150 * U

theorem prop4Energies_strictMono {U : ℝ} (hU : 0 < U) : StrictMono (prop4Energies U) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hij' : i < j := hij
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [prop4Energies] <;> linarith

/-- Inverse temperatures of Proposition 4:
`β_b = ln(21/19)/U`, `β_h = ln(500/499)/U`, `β_c = ln(180/179)/U`. -/
noncomputable def prop4BetaB (U : ℝ) : ℝ := Real.log (21 / 19 : ℝ) / U
noncomputable def prop4BetaH (U : ℝ) : ℝ := Real.log (500 / 499 : ℝ) / U
noncomputable def prop4BetaC (U : ℝ) : ℝ := Real.log (180 / 179 : ℝ) / U

theorem prop4_beta_order {U : ℝ} (hU : 0 < U) :
    0 < prop4BetaH U ∧ prop4BetaH U < prop4BetaC U ∧ prop4BetaC U < prop4BetaB U := by
  have h1 : 0 < Real.log (500 / 499 : ℝ) := Real.log_pos (by norm_num)
  have h2 : Real.log (500 / 499 : ℝ) < Real.log (180 / 179 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : Real.log (180 / 179 : ℝ) < Real.log (21 / 19 : ℝ) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨div_pos h1 hU, ?_, ?_⟩
  · unfold prop4BetaH prop4BetaC
    rw [div_lt_iff₀ hU, div_mul_cancel₀ _ (ne_of_gt hU)]
    exact h2
  · unfold prop4BetaC prop4BetaB
    rw [div_lt_iff₀ hU, div_mul_cancel₀ _ (ne_of_gt hU)]
    exact h3

/-- Power weights `(1, x, x^13, x^150)`. -/
def prop4PowerWeights (x : ℝ) : Fin 4 → ℝ
  | 0 => 1
  | 1 => x
  | 2 => x ^ 13
  | 3 => x ^ 150

private lemma prop4_exp_neg_log_ratio {U r : ℝ} (hU : U ≠ 0) (hr : 0 < r) :
    Real.exp (-(Real.log r / U) * U) = r⁻¹ := by
  have harg : -(Real.log r / U) * U = -Real.log r := by
    rw [neg_mul, div_mul_cancel₀ _ hU]
  rw [harg, Real.exp_neg, Real.exp_log hr]

theorem prop4_boltzmannWeight_eq_power {U β : ℝ} :
    boltzmannWeight (prop4Energies U) β = prop4PowerWeights (Real.exp (-β * U)) := by
  funext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simp only [boltzmannWeight, prop4Energies, prop4PowerWeights, mul_zero, Real.exp_zero]
  · simp only [boltzmannWeight, prop4Energies, prop4PowerWeights]
  · have harg : -β * (13 * U) = ((13 : ℕ) : ℝ) * (-β * U) := by push_cast; ring
    simp only [boltzmannWeight, prop4Energies, prop4PowerWeights]
    rw [harg, DInt.exp_nat_mul_eq]
  · have harg : -β * (150 * U) = ((150 : ℕ) : ℝ) * (-β * U) := by push_cast; ring
    simp only [boltzmannWeight, prop4Energies, prop4PowerWeights]
    rw [harg, DInt.exp_nat_mul_eq]

theorem prop4_boltzmannWeight_b {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (prop4Energies U) (prop4BetaB U) = prop4PowerWeights (19 / 21 : ℝ) := by
  have hexp : Real.exp (-prop4BetaB U * U) = (19 / 21 : ℝ) := by
    unfold prop4BetaB
    rw [prop4_exp_neg_log_ratio (ne_of_gt hU) (by norm_num)]
    norm_num
  rw [prop4_boltzmannWeight_eq_power, hexp]

theorem prop4_boltzmannWeight_h {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (prop4Energies U) (prop4BetaH U) = prop4PowerWeights (499 / 500 : ℝ) := by
  have hexp : Real.exp (-prop4BetaH U * U) = (499 / 500 : ℝ) := by
    unfold prop4BetaH
    rw [prop4_exp_neg_log_ratio (ne_of_gt hU) (by norm_num)]
    norm_num
  rw [prop4_boltzmannWeight_eq_power, hexp]

theorem prop4_boltzmannWeight_c {U : ℝ} (hU : 0 < U) :
    boltzmannWeight (prop4Energies U) (prop4BetaC U) = prop4PowerWeights (179 / 180 : ℝ) := by
  have hexp : Real.exp (-prop4BetaC U * U) = (179 / 180 : ℝ) := by
    unfold prop4BetaC
    rw [prop4_exp_neg_log_ratio (ne_of_gt hU) (by norm_num)]
    norm_num
  rw [prop4_boltzmannWeight_eq_power, hexp]

/-- Generator `M` of Proposition 4 (`τ = 1`, independent of `U > 0`). -/
noncomputable def prop4Generator (U : ℝ) : Fin 4 → Fin 4 → ℝ :=
  reversibleGenerator (boltzmannWeight (prop4Energies U) (prop4BetaB U)) robustConductance 1

/-- Explicit `U`-independent generator of Proposition 4. -/
noncomputable def prop4ExplicitGenerator : Fin 4 → Fin 4 → ℝ :=
  reversibleGenerator (prop4PowerWeights (19 / 21 : ℝ)) robustConductance 1

theorem prop4Generator_eq_explicit {U : ℝ} (hU : 0 < U) :
    prop4Generator U = prop4ExplicitGenerator := by
  unfold prop4Generator prop4ExplicitGenerator
  rw [prop4_boltzmannWeight_b hU]

theorem prop4_generator_properties {U : ℝ} (hU : 0 < U) :
    IsColumnConservative (prop4Generator U) ∧
    HasPosOffDiag (prop4Generator U) ∧
    SatisfiesDetailedBalance (prop4Generator U) (boltzmannWeight (prop4Energies U) (prop4BetaB U)) ∧
    SatisfiesDetailedBalance (prop4Generator U) (thermalDist (prop4Energies U) (prop4BetaB U)) := by
  have hcons := reversibleGenerator_isColumnConservative
    (boltzmannWeight (prop4Energies U) (prop4BetaB U)) robustConductance 1
  have hpos := reversibleGenerator_hasPosOffDiag
    (boltzmannWeight (prop4Energies U) (prop4BetaB U)) robustConductance 1
    (fun i => boltzmannWeight_pos _ _ i) robustConductance_pos (by norm_num)
  have hdb := reversibleGenerator_detailedBalance
    (boltzmannWeight (prop4Energies U) (prop4BetaB U)) robustConductance robustConductance_symm 1
  have hdb_pi := detailedBalance_thermalDist_of_weights _ (prop4Energies U) (prop4BetaB U) hdb
  exact ⟨hcons, hpos, hdb, hdb_pi⟩

/-! ### Certified binary-power checkpoints for `19/21`, `499/500`, `179/180` -/

private theorem mem_pow13_pow150_of_chain
    {p : ℤ} {q : ℕ} (hq : 0 < q)
    {x1 p2 p4 p8 p16 p32 p64 p128 x13 x150 : DInt}
    (hx1 : (DInt.ofRat p q).subset x1 = true)
    (hch : DInt.checkSqChain x1 [p2, p4, p8, p16, p32, p64, p128] = true)
    (h13 : ((p8.mul p4).mul x1).subset x13 = true)
    (h150 : (((p128.mul p16).mul p4).mul p2).subset x150 = true) :
    (DVec4.of4 (DInt.ofInt 1) x1 x13 x150).Mem (prop4PowerWeights ((p : ℝ) / (q : ℝ))) := by
  let r : ℝ := (p : ℝ) / (q : ℝ)
  have h1 : x1.Mem r := DInt.mem_of_subset (DInt.mem_ofRat p q hq) hx1
  simp only [DInt.checkSqChain, Bool.and_eq_true, and_assoc] at hch
  rcases hch with ⟨hc2, hc4, hc8, hc16, hc32, hc64, hc128, _⟩
  have h2 : p2.Mem (r ^ 2) := DInt.mem_of_subset (by simpa only [sq] using DInt.mem_mul h1 h1) hc2
  have h4 : p4.Mem (r ^ 4) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h2 h2) hc4
    have heq : r ^ 2 * r ^ 2 = r ^ 4 := by ring
    rwa [heq] at h
  have h8 : p8.Mem (r ^ 8) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h4 h4) hc8
    have heq : r ^ 4 * r ^ 4 = r ^ 8 := by ring
    rwa [heq] at h
  have h16 : p16.Mem (r ^ 16) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h8 h8) hc16
    have heq : r ^ 8 * r ^ 8 = r ^ 16 := by ring
    rwa [heq] at h
  have h32 : p32.Mem (r ^ 32) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h16 h16) hc32
    have heq : r ^ 16 * r ^ 16 = r ^ 32 := by ring
    rwa [heq] at h
  have h64 : p64.Mem (r ^ 64) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h32 h32) hc64
    have heq : r ^ 32 * r ^ 32 = r ^ 64 := by ring
    rwa [heq] at h
  have h128 : p128.Mem (r ^ 128) := by
    have h := DInt.mem_of_subset (DInt.mem_mul h64 h64) hc128
    have heq : r ^ 64 * r ^ 64 = r ^ 128 := by ring
    rwa [heq] at h
  have hm13 : x13.Mem (r ^ 13) := by
    have h := DInt.mem_of_subset (DInt.mem_mul (DInt.mem_mul h8 h4) h1) h13
    have heq : r ^ 8 * r ^ 4 * r = r ^ 13 := by ring
    rwa [heq] at h
  have hm150 : x150.Mem (r ^ 150) := by
    have h := DInt.mem_of_subset
      (DInt.mem_mul (DInt.mem_mul (DInt.mem_mul h128 h16) h4) h2) h150
    have heq : r ^ 128 * r ^ 16 * r ^ 4 * r ^ 2 = r ^ 150 := by ring
    rwa [heq] at h
  intro i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simpa only [DVec4.of4, prop4PowerWeights, Int.cast_one] using DInt.mem_ofInt 1
  · exact h1
  · exact hm13
  · exact hm150

private def xb1 : DInt := ⟨307874522452277657419243692438266477031, 307874522452277657419243692438266477032⟩
private def xb2 : DInt := ⟨278553139361584547188839531253669669694, 278553139361584547188839531253669669696⟩
private def xb4 : DInt := ⟨228021957617986443390410591343706917821, 228021957617986443390410591343706917825⟩
private def xb8 : DInt := ⟨152796671853464406749665513209533215260, 152796671853464406749665513209533215266⟩
private def xb16 : DInt := ⟨68610146158174883162097220829885675324, 68610146158174883162097220829885675330⟩
private def xb32 : DInt := ⟨13833664666320575065354137210701416917, 13833664666320575065354137210701416921⟩
private def xb64 : DInt := ⟨562386702055206710893524171106983183, 562386702055206710893524171106983184⟩
private def xb128 : DInt := ⟨929459864495465817582419725130270, 929459864495465817582419725130271⟩
private def xb13 : DInt := ⟨92637201278737074349640233577135331561, 92637201278737074349640233577135331569⟩
private def xb150 : DInt := ⟨102798168663423722338581363542330, 102798168663423722338581363542332⟩

private def prop4QLit : DVec4 := DVec4.of4 (DInt.ofInt 1) xb1 xb13 xb150

private def xh1 : DInt := ⟨339601802187096586536447858216904675033, 339601802187096586536447858216904675034⟩
private def xh2 : DInt := ⟨338922598582722393363374962500470865682, 338922598582722393363374962500470865685⟩
private def xh4 : DInt := ⟨337568263878785834679494916150318984101, 337568263878785834679494916150318984108⟩
private def xh8 : DInt := ⟨334875808609305286963005128310138641729, 334875808609305286963005128310138641744⟩
private def xh16 : DInt := ⟨329555152112219795542984317795727320567, 329555152112219795542984317795727320597⟩
private def xh32 : DInt := ⟨319166106861311712888771582060808166577, 319166106861311712888771582060808166636⟩
private def xh64 : DInt := ⟨299360218664148784756702090926632381606, 299360218664148784756702090926632381718⟩
private def xh128 : DInt := ⟨263359342799765374626425293936918627233, 263359342799765374626425293936918627431⟩
private def xh13 : DInt := ⟨331540418792271266223299565379616990143, 331540418792271266223299565379616990168⟩
private def xh150 : DInt := ⟨252011661765118986074584758301020973630, 252011661765118986074584758301020973853⟩

private def xc1 : DInt := ⟨338391909326933249777466970723813943614, 338391909326933249777466970723813943615⟩
private def xc2 : DInt := ⟨336511954275116953945369931997570532815, 336511954275116953945369931997570532818⟩
private def xc4 : DInt := ⟨332783318732377232140851789849819674131, 332783318732377232140851789849819674138⟩
private def xc8 : DInt := ⟨325449532482726368594247310503962820718, 325449532482726368594247310503962820733⟩
private def xc16 : DInt := ⟨311263258074827359978753583781648448919, 311263258074827359978753583781648448948⟩
private def xc32 : DInt := ⟨284718884213788521641458113662556617159, 284718884213788521641458113662556617213⟩
private def xc64 : DInt := ⟨238228162574111279802645105537897759628, 238228162574111279802645105537897759719⟩
private def xc128 : DInt := ⟨166781070547282169263854158039894617208, 166781070547282169263854158039894617336⟩
private def xc13 : DInt := ⟨316509158585463416093816058756870998230, 316509158585463416093816058756870998254⟩
private def xc150 : DInt := ⟨147542903765216479104025564664751760470, 147542903765216479104025564664751760604⟩

private def prop4MLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨-237031438851072745158636648618131396558, -237031438851072745158636648618131396528⟩
               ⟨5601047759518647108607146038326904760, 5601047759518647108607146038326904761⟩
               ⟨852067046770029912512290017009147601485, 852067046770029912512290017009147601486⟩
               ⟨901067707606645051251015960479322223935, 901067707606645051251015960479322223936⟩)
    (DVec4.of4 ⟨5067614639564490241120751177533866211, 5067614639564490241120751177533866213⟩
               ⟨-2703196649989380098674789755170740212000, -2703196649989380098674789755170740211758⟩
               ⟨8965306093810325384048376323802319811142, 8965306093810325384048376323802319811173⟩
               ⟨901456601740268980923545531459244244746, 901456601740268980923545531459244244751⟩)
    (DVec4.of4 ⟨231963552001957634171499144877146870228, 231963552001957634171499144877146870249⟩
               ⟨2697595301236823605061523601766180855056, 2697595301236823605061523601766180855290⟩
               ⟨-9817373453497980708022477139453138035518, -9817373453497980708022477139453138035479⟩
               ⟨281987640692475654320304871008799949271, 281987640692475654320304871008799949297⟩)
    (DVec4.of4 ⟨272209550620746016752563450660089, 272209550620746016752563450660096⟩
               ⟨300993037846504659007366232451942, 300993037846504659007366232451949⟩
               ⟨312917625411461810798641670622852, 312917625411461810798641670622859⟩
               ⟨-2084511950039389686494866362947366417984, -2084511950039389686494866362947366417952⟩)

private def prop4C2Lit : DInt :=
  ⟨14842113492377823238350769906189376061717, 14842113492377823238350769906189376062060⟩

private def prop4C1Lit : DInt :=
  ⟨93207849274021312654867373834278100671001, 93207849274021312654867373834278100689217⟩

private def prop4C0Lit : DInt :=
  ⟨92236275932517619493477472381131214999057, 92236275932517619493477472381131215118973⟩

private def prop4Mu2D : DInt :=
  DInt.ofRatInterval (-12199282300) 10000000000 (-12199282299) 10000000000

private def prop4BLit : DMat4 :=
  DMat4.ofRows
    (DVec4.of4 ⟨178088626692970027821063759706712982670, 178088626726998264513157606053050443444⟩
               ⟨5067614639564490241120751177533866211, 5067614639564490241120751177533866213⟩
               ⟨231963552001957634171499144877146870228, 231963552001957634171499144877146870249⟩
               ⟨272209550620746016752563450660089, 272209550620746016752563450660096⟩)
    (DVec4.of4 ⟨5601047759518647108607146038326904760, 5601047759518647108607146038326904761⟩
               ⟨-2288076584445337325695089346845895832772, -2288076584411309089002995500499558371786⟩
               ⟨2697595301236823605061523601766180855056, 2697595301236823605061523601766180855290⟩
               ⟨300993037846504659007366232451942, 300993037846504659007366232451949⟩)
    (DVec4.of4 ⟨852067046770029912512290017009147601485, 852067046770029912512290017009147601486⟩
               ⟨8965306093810325384048376323802319811142, 8965306093810325384048376323802319811173⟩
               ⟨-9402253387953937935042776731128293656290, -9402253387919909698350682884781956195507⟩
               ⟨312917625411461810798641670622852, 312917625411461810798641670622859⟩)
    (DVec4.of4 ⟨901067707606645051251015960479322223935, 901067707606645051251015960479322223936⟩
               ⟨901456601740268980923545531459244244746, 901456601740268980923545531459244244751⟩
               ⟨281987640692475654320304871008799949271, 281987640692475654320304871008799949297⟩
               ⟨-1669391884495346913515165954622522038756, -1669391884461318676823072108276184577980⟩)

private def prop4DenLit : DInt :=
  ⟨38518217178876751088704766332017766170263, 38518217198041301449199450389244385588149⟩

private def prop4EllLit : DVec4 :=
  DVec4.of4
    ⟨340282366920938463463374607431768211456, 340282366920938463463374607431768211456⟩
    ⟨-299461925489600534367129674334049970332, -299461925334476333367328729047628747518⟩
    ⟨-254707498482320155845912221393078986427, -254707498346706946100021795680921161853⟩
    ⟨-21060869071975716918649785493322722624, -21060869033512563002262432773596745405⟩

private def prop4PhLit : DVec4 :=
  DVec4.of4
    ⟨91648541244545958219357011615284267582, 91648541244545958219357011615284267601⟩
    ⟨91465244162056866302918297592053699046, 91465244162056866302918297592053699067⟩
    ⟨89294064869888597547593102140358535337, 89294064869888597547593102140358535364⟩
    ⟨67874516644447041393506196084071709419, 67874516644447041393506196084071709494⟩

private def prop4PcLit : DVec4 :=
  DVec4.of4
    ⟨101329675641610314477336456599332502601, 101329675641610314477336456599332502616⟩
    ⟨100766732999156923841351254062669544253, 100766732999156923841351254062669544269⟩
    ⟨94250462247770819158397514207929510243, 94250462247770819158397514207929510265⟩
    ⟨43935496032400405986289382561836654309, 43935496032400405986289382561836654357⟩

private theorem prop4QLit_mem {U : ℝ} (hU : 0 < U) :
    prop4QLit.Mem (boltzmannWeight (prop4Energies U) (prop4BetaB U)) := by
  rw [prop4_boltzmannWeight_b hU]
  have h := mem_pow13_pow150_of_chain (p := 19) (q := 21) (by decide)
    (x1 := xb1) (p2 := xb2) (p4 := xb4) (p8 := xb8) (p16 := xb16)
    (p32 := xb32) (p64 := xb64) (p128 := xb128) (x13 := xb13) (x150 := xb150)
    (by decide) (by decide) (by decide) (by decide)
  simpa only [prop4QLit, Int.cast_ofNat, Nat.cast_ofNat] using h

private theorem prop4MLit_mem {U : ℝ} (hU : 0 < U) :
    prop4MLit.Mem (prop4Generator U) :=
  DMat4.mem_of_subset (DMat4.mem_fromConductances (prop4QLit_mem hU) robustCondD_mem) (by decide)

private theorem prop4PhLit_mem {U : ℝ} (hU : 0 < U) :
    prop4PhLit.Mem (thermalDist (prop4Energies U) (prop4BetaH U)) := by
  let whD : DVec4 := DVec4.of4 (DInt.ofInt 1) xh1 xh13 xh150
  have hwh : whD.Mem (boltzmannWeight (prop4Energies U) (prop4BetaH U)) := by
    rw [prop4_boltzmannWeight_h hU]
    have h := mem_pow13_pow150_of_chain (p := 499) (q := 500) (by decide)
      (x1 := xh1) (p2 := xh2) (p4 := xh4) (p8 := xh8) (p16 := xh16)
      (p32 := xh32) (p64 := xh64) (p128 := xh128) (x13 := xh13) (x150 := xh150)
      (by decide) (by decide) (by decide) (by decide)
    simpa only [whD, Int.cast_ofNat, Nat.cast_ofNat] using h
  have hZ : whD.sum4.Mem (partitionFn (prop4Energies U) (prop4BetaH U)) := DVec4.mem_sum4 hwh
  have hZpos : 0 < whD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwh hZ hZpos) (by decide)

private theorem prop4PcLit_mem {U : ℝ} (hU : 0 < U) :
    prop4PcLit.Mem (thermalDist (prop4Energies U) (prop4BetaC U)) := by
  let wcD : DVec4 := DVec4.of4 (DInt.ofInt 1) xc1 xc13 xc150
  have hwc : wcD.Mem (boltzmannWeight (prop4Energies U) (prop4BetaC U)) := by
    rw [prop4_boltzmannWeight_c hU]
    have h := mem_pow13_pow150_of_chain (p := 179) (q := 180) (by decide)
      (x1 := xc1) (p2 := xc2) (p4 := xc4) (p8 := xc8) (p16 := xc16)
      (p32 := xc32) (p64 := xc64) (p128 := xc128) (x13 := xc13) (x150 := xc150)
      (by decide) (by decide) (by decide) (by decide)
    simpa only [wcD, Int.cast_ofNat, Nat.cast_ofNat] using h
  have hZ : wcD.sum4.Mem (partitionFn (prop4Energies U) (prop4BetaC U)) := DVec4.mem_sum4 hwc
  have hZpos : 0 < wcD.sum4.lo := by decide
  exact DVec4.mem_of_subset (DVec4.mem_thermal hwc hZ hZpos) (by decide)

theorem prop4_spectrum {U : ℝ} (hU : 0 < U) :
    ∃ lam2 lam3 lam4 : ℝ,
      ((-12199282300 : ℝ) / 10000000000 < lam2 ∧ lam2 < (-12199282299 : ℝ) / 10000000000) ∧
      ((-61258309069 : ℝ) / 10000000000 < lam3 ∧ lam3 < (-61258309068 : ℝ) / 10000000000) ∧
      ((-362712922746 : ℝ) / 10000000000 < lam4 ∧ lam4 < (-362712922745 : ℝ) / 10000000000) ∧
      (lam4 < lam3 ∧ lam3 < lam2 ∧ lam2 < 0) ∧
      (∀ z : ℝ, charPoly4 (prop4Generator U) z = z * (z - lam2) * (z - lam3) * (z - lam4)) ∧
      (∀ z : ℝ, charPoly4 (prop4Generator U) z = 0 ↔ z = 0 ∨ z = lam2 ∨ z = lam3 ∨ z = lam4) := by
  have hM := prop4MLit_mem hU
  have hc2 : prop4C2Lit.Mem (charCubicC2 (prop4Generator U)) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC2 hM) (by decide)
  have hc1 : prop4C1Lit.Mem (charCubicC1 (prop4Generator U)) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC1 hM) (by decide)
  have hc0 : prop4C0Lit.Mem (charCubicC0 (prop4Generator U)) :=
    DInt.mem_of_subset (DMat4.mem_charCubicC0 hM) (by decide)
  have hfa2 : charCubic (prop4Generator U) ((-12199282300 : ℝ) / 10000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-12199282300) 10000000000 (by decide))) (by decide)
  have hfb2 : 0 < charCubic (prop4Generator U) ((-12199282299 : ℝ) / 10000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-12199282299) 10000000000 (by decide))) (by decide)
  have hfa3 : 0 < charCubic (prop4Generator U) ((-61258309069 : ℝ) / 10000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-61258309069) 10000000000 (by decide))) (by decide)
  have hfb3 : charCubic (prop4Generator U) ((-61258309068 : ℝ) / 10000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-61258309068) 10000000000 (by decide))) (by decide)
  have hfa4 : charCubic (prop4Generator U) ((-362712922746 : ℝ) / 10000000000) < 0 :=
    DInt.mem_neg_of_isNeg
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-362712922746) 10000000000 (by decide))) (by decide)
  have hfb4 : 0 < charCubic (prop4Generator U) ((-362712922745 : ℝ) / 10000000000) :=
    DInt.mem_pos
      (DInt.mem_evalMonicCubic hc2 hc1 hc0
        (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
          DInt.mem_ofRat (-362712922745) 10000000000 (by decide))) (by decide)
  exact four_state_spectrum_of_brackets (prop4Generator U) (prop4_generator_properties hU).1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hfa2 hfb2 hfa3 hfb3 hfa4 hfb4

/-- **Proposition 4** (`prop:rational`) of the manuscript: for every `U > 0` (`τ = 1`), all four
triplets strictly fail Eqs. (1)–(2) with the claimed relative margin lower bounds, all three
nonzero eigenvalues are simple and bracketed, and the unique slow left eigenvector normalized by
`ℓ_0 = 1` (1-based `ℓ_1 = 1`) satisfies all claimed bounds on `b(β_h)`, `b(β_c)`,
`|b(β_c)| - |b(β_h)| ∈ [0.0021536654, 0.0021536656]`, and
`(|b(β_c)| - |b(β_h)|) / |b(β_h)| ∈ [0.0122379, 0.0122380]`, giving `|b(β_h)| < |b(β_c)|`
(for `ℓ` and hence for every nonzero left eigenvector `ℓ'` of `λ_2`). -/
theorem proposition4_rational {U : ℝ} (hU : 0 < U) :
    let E := prop4Energies U
    let β_b := prop4BetaB U
    let β_h := prop4BetaH U
    let β_c := prop4BetaC U
    let M := prop4Generator U
    -- (0) Generator validity and temperature ordering
    (0 < β_h ∧ β_h < β_c ∧ β_c < β_b) ∧
    IsColumnConservative M ∧ HasPosOffDiag M ∧
    SatisfiesDetailedBalance M (boltzmannWeight E β_b) ∧
    -- (1) All four triplets fail strictly with certified relative margin lower bounds
    (∀ i j k : Fin 4, i < j → j < k → TripletFailsStrictly M E β_b i j k) ∧
    ((10425 : ℝ) / 10000 ≤ tripletRelativeMargin M E β_b 0 1 2 ∧
     (10231 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 0 1 3 ∧
     (11358 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 0 2 3 ∧
     (11986 : ℝ) / 10000000 ≤ tripletRelativeMargin M E β_b 1 2 3) ∧
    -- (2)-(3) Simple nonzero spectrum, slow mode, and exact amplitude/gap bounds
    ∃ lam2 lam3 lam4 : ℝ,
      ((-12199282300 : ℝ) / 10000000000 < lam2 ∧ lam2 < (-12199282299 : ℝ) / 10000000000) ∧
      ((-61258309069 : ℝ) / 10000000000 < lam3 ∧ lam3 < (-61258309068 : ℝ) / 10000000000) ∧
      ((-362712922746 : ℝ) / 10000000000 < lam4 ∧ lam4 < (-362712922745 : ℝ) / 10000000000) ∧
      (∀ z : ℝ, charPoly4 M z = z * (z - lam2) * (z - lam3) * (z - lam4)) ∧
      ∃ ell V2 : Fin 4 → ℝ,
        IsLeftEigenvector M lam2 ell ∧ ell 0 = 1 ∧
        IsRightEigenvector M lam2 V2 ∧ dot ell V2 = 1 ∧
        ((-1759821412 : ℝ) / 10000000000 ≤ modeAmplitude E ell β_h ∧
          modeAmplitude E ell β_h ≤ (-1759821409 : ℝ) / 10000000000) ∧
        ((-1781358067 : ℝ) / 10000000000 ≤ modeAmplitude E ell β_c ∧
          modeAmplitude E ell β_c ≤ (-1781358064 : ℝ) / 10000000000) ∧
        ((21536654 : ℝ) / 10000000000 ≤ |modeAmplitude E ell β_c| - |modeAmplitude E ell β_h| ∧
          |modeAmplitude E ell β_c| - |modeAmplitude E ell β_h| ≤ (21536656 : ℝ) / 10000000000) ∧
        ((122379 : ℝ) / 10000000 ≤
            (|modeAmplitude E ell β_c| - |modeAmplitude E ell β_h|) / |modeAmplitude E ell β_h| ∧
          (|modeAmplitude E ell β_c| - |modeAmplitude E ell β_h|) / |modeAmplitude E ell β_h| ≤
            (122380 : ℝ) / 10000000) ∧
        (|modeAmplitude E ell β_h| < |modeAmplitude E ell β_c|) ∧
        (∀ ell' : Fin 4 → ℝ, IsLeftEigenvector M lam2 ell' →
          |modeAmplitude E ell' β_h| < |modeAmplitude E ell' β_c|) := by
  dsimp only
  have hprops := prop4_generator_properties hU
  have hM := prop4MLit_mem hU
  have hq := prop4QLit_mem hU
  have ht012 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000)
    (by decide : checkTripletFail1 prop4MLit prop4QLit 0 1 2 10425 10000 = true)
  have ht013 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail1 prop4MLit prop4QLit 0 1 3 10231 10000000 = true)
  have ht023 := triplet_fails_branch1_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail1 prop4MLit prop4QLit 0 2 3 11358 10000000 = true)
  have ht123 := triplet_fails_branch2_of_check hM hq (by decide : 0 < 10000000)
    (by decide : checkTripletFail2 prop4MLit prop4QLit 1 2 3 11986 10000000 = true)
  have htrip : ∀ i j k : Fin 4, i < j → j < k →
      TripletFailsStrictly (prop4Generator U) (prop4Energies U) (prop4BetaB U) i j k :=
    forall_fin4_triple ht012.2.2.1 ht013.2.2.1 ht023.2.2.1 ht123.2.2.1
  have hmar012 : (10425 : ℝ) / 10000 ≤
      tripletRelativeMargin (prop4Generator U) (prop4Energies U) (prop4BetaB U) 0 1 2 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht012.2.2.2
  have hmar013 : (10231 : ℝ) / 10000000 ≤
      tripletRelativeMargin (prop4Generator U) (prop4Energies U) (prop4BetaB U) 0 1 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht013.2.2.2
  have hmar023 : (11358 : ℝ) / 10000000 ≤
      tripletRelativeMargin (prop4Generator U) (prop4Energies U) (prop4BetaB U) 0 2 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht023.2.2.2
  have hmar123 : (11986 : ℝ) / 10000000 ≤
      tripletRelativeMargin (prop4Generator U) (prop4Energies U) (prop4BetaB U) 1 2 3 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using ht123.2.2.2
  obtain ⟨lam2, lam3, lam4, hl2, hl3, hl4, _, hfac, _⟩ := prop4_spectrum hU
  have hchar : charPoly4 (prop4Generator U) lam2 = 0 := by rw [hfac lam2]; ring
  have hl2_mem : prop4Mu2D.Mem lam2 :=
    DInt.mem_ofRatInterval (by decide) (by decide)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.1)
      (by simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using le_of_lt hl2.2)
  have hB_mem : prop4BLit.Mem (leftEigenMatrix (prop4Generator U) lam2) :=
    DMat4.mem_of_subset (DMat4.mem_leftEigen hM hl2_mem) (by decide)
  have hden_mem : prop4DenLit.Mem (minor3 (leftEigenMatrix (prop4Generator U) lam2) 0 0) :=
    DInt.mem_of_subset (DMat4.mem_minor3 hB_mem 0 0) (by decide)
  have hden_ne : minor3 (leftEigenMatrix (prop4Generator U) lam2) 0 0 ≠ 0 :=
    ne_of_gt (DInt.mem_pos hden_mem (by decide))
  obtain ⟨hell, hell0, huniq⟩ := leftEigenvector_cramer0 (prop4Generator U) lam2 hchar hden_ne
  let ell := cramerSolve0 (leftEigenMatrix (prop4Generator U) lam2)
  obtain ⟨V2, hV2, hdot1⟩ :=
    rightEigenvector_of_leftEigenvector (prop4Generator U)
      (thermalDist (prop4Energies U) (prop4BetaB U)) ell lam2
      (fun i => thermalDist_pos (by decide) _ _ i) hprops.2.2.2 hell
  have hell_mem : prop4EllLit.Mem ell :=
    DVec4.mem_of_subset (DMat4.mem_cramer0 hB_mem hden_mem (by decide)) (by decide)
  have hph_mem := prop4PhLit_mem hU
  have hpc_mem := prop4PcLit_mem hU
  let bhD : DInt := prop4EllLit.dot prop4PhLit
  let bcD : DInt := prop4EllLit.dot prop4PcLit
  let gapD : DInt := (prop4EllLit.dot (prop4PcLit.sub prop4PhLit)).neg
  let relD : DInt := gapD.div bhD.neg
  have hbh_mem : bhD.Mem (modeAmplitude (prop4Energies U) ell (prop4BetaH U)) :=
    DVec4.mem_dot hell_mem hph_mem
  have hbc_mem : bcD.Mem (modeAmplitude (prop4Energies U) ell (prop4BetaC U)) :=
    DVec4.mem_dot hell_mem hpc_mem
  have hbh_neg : modeAmplitude (prop4Energies U) ell (prop4BetaH U) < 0 :=
    DInt.mem_neg_of_isNeg hbh_mem (by decide)
  have hbc_neg : modeAmplitude (prop4Energies U) ell (prop4BetaC U) < 0 :=
    DInt.mem_neg_of_isNeg hbc_mem (by decide)
  have hgap_eq :
      |modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
      |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| =
      -(dot ell (fun i => thermalDist (prop4Energies U) (prop4BetaC U) i -
        thermalDist (prop4Energies U) (prop4BetaH U) i)) := by
    rw [abs_of_neg hbc_neg, abs_of_neg hbh_neg]
    unfold modeAmplitude dot
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    ring
  have hgap_mem : gapD.Mem
      (|modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
       |modeAmplitude (prop4Energies U) ell (prop4BetaH U)|) := by
    rw [hgap_eq]
    exact DInt.mem_neg (DVec4.mem_dot hell_mem (DVec4.mem_sub hpc_mem hph_mem))
  have habs_bh_mem : bhD.neg.Mem |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| := by
    rw [abs_of_neg hbh_neg]
    exact DInt.mem_neg hbh_mem
  have hrel_mem : relD.Mem
      ((|modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
        |modeAmplitude (prop4Energies U) ell (prop4BetaH U)|) /
        |modeAmplitude (prop4Energies U) ell (prop4BetaH U)|) :=
    DInt.mem_div_pos hgap_mem habs_bh_mem (by decide)
  have hbh_lo : (-1759821412 : ℝ) / 10000000000 ≤
      modeAmplitude (prop4Energies U) ell (prop4BetaH U) := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbh_mem (by decide) (by decide : bhD.geRat (-1759821412) 10000000000 = true)
  have hbh_hi : modeAmplitude (prop4Energies U) ell (prop4BetaH U) ≤
      (-1759821409 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbh_mem (by decide) (by decide : bhD.leRat (-1759821409) 10000000000 = true)
  have hbc_lo : (-1781358067 : ℝ) / 10000000000 ≤
      modeAmplitude (prop4Energies U) ell (prop4BetaC U) := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hbc_mem (by decide) (by decide : bcD.geRat (-1781358067) 10000000000 = true)
  have hbc_hi : modeAmplitude (prop4Energies U) ell (prop4BetaC U) ≤
      (-1781358064 : ℝ) / 10000000000 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hbc_mem (by decide) (by decide : bcD.leRat (-1781358064) 10000000000 = true)
  have hgap_lo : (21536654 : ℝ) / 10000000000 ≤
      |modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
      |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hgap_mem (by decide) (by decide : gapD.geRat 21536654 10000000000 = true)
  have hgap_hi :
      |modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
      |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| ≤
      (21536656 : ℝ) / 10000000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hgap_mem (by decide) (by decide : gapD.leRat 21536656 10000000000 = true)
  have hrel_lo : (122379 : ℝ) / 10000000 ≤
      (|modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
       |modeAmplitude (prop4Energies U) ell (prop4BetaH U)|) /
        |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_geRat hrel_mem (by decide) (by decide : relD.geRat 122379 10000000 = true)
  have hrel_hi :
      (|modeAmplitude (prop4Energies U) ell (prop4BetaC U)| -
       |modeAmplitude (prop4Energies U) ell (prop4BetaH U)|) /
        |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| ≤
      (122380 : ℝ) / 10000000 := by
    simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
      DInt.mem_leRat hrel_mem (by decide) (by decide : relD.leRat 122380 10000000 = true)
  have habs_lt : |modeAmplitude (prop4Energies U) ell (prop4BetaH U)| <
      |modeAmplitude (prop4Energies U) ell (prop4BetaC U)| := by linarith
  refine ⟨prop4_beta_order hU, hprops.1, hprops.2.1, hprops.2.2.1,
    htrip, ⟨hmar012, hmar013, hmar023, hmar123⟩,
    lam2, lam3, lam4, hl2, hl3, hl4, hfac, ell, V2, hell, hell0, hV2, hdot1,
    ⟨hbh_lo, hbh_hi⟩, ⟨hbc_lo, hbc_hi⟩, ⟨hgap_lo, hgap_hi⟩, ⟨hrel_lo, hrel_hi⟩, habs_lt, ?_⟩
  intro ell' hell'
  obtain ⟨hc_ne, hscale⟩ := huniq ell' hell'
  exact directMpemba_of_scale (prop4Energies U) ell ell' (ell' 0)
    (prop4BetaH U) (prop4BetaC U) hc_ne hscale habs_lt

end MpembaFourState
