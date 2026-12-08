variable {Item : Type}
variable {prayer movements cover wearing : Item}
variable {Prohibited Invalid : Item → Prop}
variable {PartOf ConditionOf : Item → Item → Prop}
variable {CoversAwra StandsOn Knows KnowsRuling : Prop}
variable {CommandedToReturn MuchActionNeeded OpposesPrayer ProhibitedByCommand
          PrayerIsGeneralOpposite PrayerIsMereAbstention : Prop}

theorem Arg1_claimant
-- Ph1 الثوب المغصوب لا تجوز الصلاة فيه
-- SO1 لا خلاف في تحريم لبس الثوب المغصوب في الصلاة وغيرها
-- Ist1 وإنما الكلام في بطلان الصلاة بذلك
    (Res1 : Prohibited movements)                          -- الحركات الواقعة في الصلاة منهي عنها
    (Res2 : PartOf movements prayer)                       -- وهو جزء الصلاة
    (Fd1 : ∀ x, Prohibited x → Invalid x)                  -- النهي في العبادة يقتضي الفساد
    (Fd2 : ∀ p w, PartOf p w → Invalid p → Invalid w)      -- فساد الجزء يستلزم فساد المركب
    : Invalid prayer := by
  have R1 : Invalid movements := Fd1 movements Res1
  exact Fd2 movements prayer Res2 R1

theorem Arg1_rebuttall
    (P1 : ¬StandsOn → ∀ x, Prohibited x → x = wearing)   -- النهي إنما يتوجه إلى لبسه
    (P2 : wearing ≠ movements)                            -- أمر خارج عن الحركات
    (R3 : ¬Prohibited movements → ¬Invalid prayer)        -- ومع ارتفاع النهي ينتفي البطلان
    (hWorn : ¬StandsOn)                                   -- the garment case
    : ¬Invalid prayer := by
  have hNot : ¬Prohibited movements := by
    intro h
    exact P2 (P1 hWorn movements h).symm
  exact R3 hNot

variable {returnAct generalOpposite : Item}
variable {Commanded : Item → Prop}
variable {Opposes : Item → Item → Prop}
variable {Specific : Item → Prop}
variable {MuchActionNeeded : Prop}

theorem Arg2_claimant
    (Res4 : Commanded returnAct)                                   -- مأمور بإبانة المغصوب ورده
    (Res5 : MuchActionNeeded → Opposes movements returnAct)        -- إذا افتقر إلى فعل كثير كان مضاداً
    (Fd3 : ∀ c a, Commanded c → Opposes a c → Prohibited a)        -- الأمر بالشيء يقتضي النهي عن ضده
    (prohibition_reaches_prayer : Prohibited movements → Prohibited prayer)  -- last arrow of your flow
    (hMuch : MuchActionNeeded)
    : Prohibited prayer := by
  have hOpposes : Opposes movements returnAct := Res5 hMuch
  have hMovements : Prohibited movements := Fd3 returnAct movements Res4 hOpposes
  exact prohibition_reaches_prayer hMovements

theorem Arg2_rebuttal
    (Res4 : Commanded returnAct)
    (Res6 : Commanded returnAct → Prohibited generalOpposite)
    (I1 : Prohibited generalOpposite → ∀ x, Specific x → ¬Prohibited x)
    (movements_specific : Specific movements)
    : ¬Prohibited movements :=
  I1 (Res6 Res4) movements movements_specific

theorem F1_derivation
    (Res7 : CoversAwra → Prohibited cover)                 -- لتوجه النهي إلى شرط العبادة
    (cond : ConditionOf cover prayer)                      -- [stated in Res7's explanation] وهو الستر
    (Fd1 : ∀ x, Prohibited x → Invalid x)                  -- R4 "فيفسد" (not annotated as R4's dependency)
    (R5 : ∀ c w, ConditionOf c w → Invalid c → Invalid w)  -- ويبطل المشروط بفواته
    (hCovers : CoversAwra)
    : Invalid prayer :=
  R5 cover prayer cond (Fd1 cover (Res7 hCovers))

variable {PartProhibited ProhibitionExternal : Prop}

theorem R7_R8_derivation
    (Res8 : StandsOn → PartProhibited)                          -- لإذا قام فوقه أو سجد عليه
    (Fd1 : PartProhibited → Invalid prayer)                     -- لأن جزء الصلاة يكون منهياً عنه
    (Res9 : ¬StandsOn → ProhibitionExternal)                    -- لتوجه النهي إلى أمر خارج عن العبادة.
    (Res9_explanation : ProhibitionExternal → ¬Invalid prayer)  -- لم يبطل
    : (StandsOn → Invalid prayer) ∧ (¬StandsOn → ¬Invalid prayer) := by
  constructor
  · intro hStands
    exact Fd1 (Res8 hStands)
  · intro hNot
    exact Res9_explanation (Res9 hNot)

theorem R10_ignorance_of_ruling
    (Res11 : ¬KnowsRuling → ¬Charged)                              -- لامتناع تكليف الغافل
    (C2 : ¬Charged → ¬ProhibitionPresent)                          -- فلا يتوجه إليه النهي المقتضى للفساد
    (Res10_explanation : ¬ProhibitionPresent → ¬Invalid prayer)    -- إذا ارتفع النهي لم يتحقق ما يوجب الفساد
    : ¬KnowsRuling → ¬Invalid prayer :=                            -- R10: ولا يبعد اشتراط العلم بالحكم أيضاً
  fun hUnaware => Res10_explanation (C2 (Res11 hUnaware))
