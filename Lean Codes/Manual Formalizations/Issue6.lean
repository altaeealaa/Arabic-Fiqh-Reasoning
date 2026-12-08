section Issue6

variable {FatahiyyaInChain ChainWeak H1_2_Related : Prop}
variable {Invalidity23 H3Restriction MaghribReading : Prop}
variable {H5Says BuildOnLesserPermittedInAllCases : Prop}
variable {DoubtB23 DoubtAfterThird DoubtB34 RepeatPrayer InvalidPrayer
           H3PrayerIsMaghrib H32PrayerIsMaghrib
          Ph1ProcedureValid DoubtB23in4 ValidPrayer : Prop}
variable {M1IsAmmar H2Says ChainHasFatahiyya ChainWeak : Prop}
variable {H1_2Evidence H2Evidence : Prop}
variable {DoubtOnSecond ProstrationsComplete PreservesFirstTwo
          RukuSuffices RukuIsRaka
          SajidInSecondNotRaised RakaNameAttained
          SO11Unclear SO10Plausible : Prop}
variable {Doubt BuildOnCertainty BuildOnLeast Ihtiyat : Prop}
variable {NoEvidence Ph1Problematic IsPrecautionPath : Prop}

/-
Introductory rows (no inference, so no theorem):
Ph1  [الفتوى الأساسية] من شك بين الركعة الثانية والثالثة في الصلاة الرباعية، بنى على الثلاث وأتم وتشهد وسلّم، ثم استأنف ركعة من قيام، أو ركعتين من جلوس
SO1  هذا هو المشهور بين الأصحاب
SO2  واعترف الشهيد في الذكرى بأنه لم يقف على رواية صريحة فيه
SO3  مع أن ابن أبي عقيل ادعى فيه تواتر الأخبار
SA1  واستدل عليه الشيخ في التهذيب بما رواه ... عن زرارة، والموثق عن عمار   (grounds: H1, H2)
-/

theorem Rel1_not_related
    (H1_2_scenario : DoubtAfterThird)                           -- إن دخله الشك بعد دخوله في الثالثة
    (Ist2 : DoubtAfterThird → ¬DoubtB23)
    (Rel1_meaning : H1_2_Related → DoubtAfterThird → DoubtB23)
    : ¬H1_2_Related := by
  intro hRel
  have hB23 : DoubtB23 := Rel1_meaning hRel H1_2_scenario
  exact Ist2 H1_2_scenario hB23

theorem Res3_claimant
    (H3 : DoubtB23 → RepeatPrayer)                           -- لم يدر ركعتين صلى أم ثلاثاً ... يعيد
    (repeat_means_invalid : RepeatPrayer → InvalidPrayer)
    : DoubtB23 → InvalidPrayer :=
  fun h => repeat_means_invalid (H3 h)

theorem Cr1_rebuttal
    (H3_2 : DoubtB34)                                        -- إنما ذلك في الثلاث والأربع
    (Cr1 : DoubtB34 → ¬H32PrayerIsMaghrib)
    (same_prayer : H3PrayerIsMaghrib → H32PrayerIsMaghrib)
    : ¬H3PrayerIsMaghrib :=
  fun h => Cr1 H3_2 (same_prayer h)

theorem R2_H2_not_evidence
    (M1 : M1IsAmmar)                                  -- عن عمار بن موسى الساباطي
    (Res6 : M1IsAmmar → ChainHasFatahiyya)            -- باشتماله على جماعة من الفطحية
    (N1 : ChainHasFatahiyya → ChainWeak)              -- الرواية الثانية ضعيفة السند
    (R2 : ChainWeak → ¬H2Evidence)                    -- فلا تنهض حجة
    : ¬H2Evidence :=
  R2 (N1 (Res6 M1))

theorem Ph1_rebuttal
    (Rel1_not_related : ¬H1_2_Related)                       -- output of Rel1_H1_2_not_related
    (Rel1_result : ¬H1_2_Related → ¬H1_2Evidence)            -- Rel1: H1_2 is not evidence of Ph1
    (H2_result : ¬H2Evidence)                                -- output of R2_H2_not_evidence
    (Ph1_needs_evidence : (DoubtB23in4 → ValidPrayer) → H1_2Evidence ∨ H2Evidence)
    : ¬(DoubtB23in4 → ValidPrayer) := by
  intro hPh1
  rcases Ph1_needs_evidence hPh1 with h1 | h2
  · exact Rel1_result Rel1_not_related h1
  · exact H2_result h2

theorem Cl1_claimant_via_H4
    (H4 : Doubt → BuildOnCertainty)                        -- إذا شككت فابن على اليقين
    (certainty_is_least : BuildOnCertainty → BuildOnLeast)
    (b23_is_doubt : DoubtB23 → Doubt)
    : DoubtB23 → BuildOnLeast :=
  fun h => certainty_is_least (H4 (b23_is_doubt h))

theorem Cl1_claimant_via_H5
    (H5 : Doubt → BuildOnCertainty ∧ Ihtiyat)              -- يبني على اليقين ... ويحتاط
    (certainty_is_least : BuildOnCertainty → BuildOnLeast)
    (b23_is_doubt : DoubtB23 → Doubt)
    : DoubtB23 → BuildOnLeast :=
  fun h => certainty_is_least (H5 (b23_is_doubt h)).left

theorem Cl1_judgments {GuessThree CompleteAndIhtiyat GuessLessThree BuildOnLessTashSahw}
    (SO7 : DoubtB23 → GuessThree → CompleteAndIhtiyat)                                           -- [reported]
    (SO8 : DoubtB23 → GuessLessThree → BuildOnLessTashSahw)                                      -- [reported]
    (SO9 : DoubtB23 → ¬GuessThree ∧ ¬GuessLessThree → CompleteAndIhtiyat ∨ BuildOnLessTashSahw) -- [reported]
    (JF1 : NoEvidence)                                                                           -- [stated] ولم نقف على مأخذه
    (JF2 : Ph1Problematic)                                                                       -- [stated] والمسألة قوية الإشكال
    (H5 : Doubt → BuildOnCertainty ∧ Ihtiyat)                                                    -- [stated]
    (Ist3 : Ihtiyat → IsPrecautionPath)                                                          -- [stated]; [supposed] refers to H5
    (b23_is_doubt : DoubtB23 → Doubt)                                                            -- [implicit]
    (JF1_SO7 : (DoubtB23 → GuessThree → CompleteAndIhtiyat) → NoEvidence)                        -- [implicit] JF1 applies to SO7
    (JF1_SO8 : (DoubtB23 → GuessLessThree → BuildOnLessTashSahw) → NoEvidence)                   -- [implicit] JF1 applies to SO8
    (JF1_SO9 : (DoubtB23 → ¬GuessThree ∧ ¬GuessLessThree → CompleteAndIhtiyat ∨ BuildOnLessTashSahw) → NoEvidence) -- [implicit] JF1 applies to SO9
    : NoEvidence ∧ Ph1Problematic ∧ (DoubtB23 → IsPrecautionPath) := by
  have s7 : NoEvidence := JF1_SO7 SO7
  have s8 : NoEvidence := JF1_SO8 SO8
  have s9 : NoEvidence := JF1_SO9 SO9
  exact ⟨s7, JF2, fun h => Ist3 (H5 (b23_is_doubt h)).right⟩

theorem SO10_claimant
    (SO10 : DoubtOnSecond → PreservesFirstTwo)              -- محافظةً على ما سبق من اعتبار سلامة الأولتين
    (Res9 : PreservesFirstTwo → ProstrationsComplete)             -- كل موضع تعلق فيه الشك بالاثنتين يشترط فيه إكمال السجدتين
    : DoubtOnSecond → ProstrationsComplete :=
  fun h => Res9 (SO10 h)

theorem SO11_claimant
    (Res10 : RukuIsRaka)                              --لصدق مسمى الركعة
    (SO11 : RukuIsRaka → RukuSuffices)                -- الاكتفاء بالركوع
    : RukuSuffices :=
  SO11 Res10

theorem R3_from_Cond1
    (Cond1 : SajidInSecondNotRaised)                              -- لو كان ساجداً في الثانية ولما يرفع رأسه وتعلق الشك
    (Res11 : SajidInSecondNotRaised → RakaNameAttained)           -- لحصول مسمى الركعة
    (R3 : RakaNameAttained → ValidPrayer)                 -- لم أستبعد صحته
    : ValidPrayer :=
  R3 (Res11 Cond1)

theorem JF3_JF4_judgments
    (JF3 : SO11Unclear)          -- وهو غير واضح (on SO11)
    (JF4 : SO10Plausible)        -- وهو غير بعيد
    : SO11Unclear ∧ SO10Plausible :=
  ⟨JF3, JF4⟩

end Issue6
