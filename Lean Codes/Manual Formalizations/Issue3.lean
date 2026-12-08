section PreventionVsPermission_Theorem1

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Hadith : Type}

-- موضوع المسألة والحكمان المفكّكان: سلطنة المنع (Q1) مقابل وجوب الإذن المسبق (C1) ولازم الإثم (Ob1)
variable {ParentsMayPrevent          : Prop}
variable {PermissionRequired         : Prop}
variable {ExitWithoutPermissionIsSin : Prop}

-- الإجماع وأقوال العلماء (SO1–SO5, Cond1, Res1)
variable {SO1_NoDispute         : Prop} -- SO1: بلا خلاف أجده فيه
variable {ReportedConsensus     : Prop} -- SO2: ظاهر التذكرة وإيضاح الفوائد: الإجماع عليه
variable {ConsensusOnPermission : Prop} -- Cond1: تمامية الإجماع المزبور على اعتبار الإذن المسبق
variable {OpenToPreventionOnly  : Prop} -- Res1: احتمال معقد الإجماع لإرادة ولاية المنع فقط
variable {MuntahaRuling         : Prop} -- SO3: نقل المنتهى («ولهما منعه...»)
variable {SO3PermClaimHolds     : Prop} -- دعوى اعتبار الإذن في المنتهى (SO3)
variable {SO4PermClaimHolds     : Prop} -- ظاهر محكي المبسوط والوسيلة والتحرير والتذكرة (SO4)
variable {SO5Jurists            : Prop} -- SO5: ظاهر المصنف والفاضل ويحيى بن سعيد والشهيدين والكركي

-- الروايات وأسانيدها: فصل المتن (Content) عن الحجية (Hujja) (M1–M3, H1–H4, N1)
variable {h1 h2 h3 h4 : Hadith}
variable {Content     : Hadith → Prop} -- متن الرواية (H1–H4)
variable {AmmiSource  : Hadith → Prop} -- N1: كون الخبر عامّياً (H2, H3, H4)
variable {Hujja       : Hadith → Prop} -- حجية الرواية سنداً

-- استدلال المنتهى واستدراكه (SA1, Ist1)
variable {FardAyn             : Prop → Prop}
variable {FardKifaya          : Prop → Prop}
variable {ObeyParents         : Prop}
variable {Jihad               : Prop}
variable {SA1ProvesPermission : Prop}

-- القواعد الأصولية (Fd1: أصالة البراءة، Res2: عموم الأدلة)
variable {HasProof                    : Prop → Prop}
variable {GeneralEvidence             : Prop → Prop}
variable {SpecificEvidenceRestriction : Prop → Prop}


theorem C1_full
    -- [المعطيات المتفق عليها في سلطنة المنع: SO1, SO2, SO3]
    (SO1 : SO1_NoDispute)
    (SO1_object : SO1_NoDispute → ParentsMayPrevent)
    (SO2 : ReportedConsensus)
    (SO3 : MuntahaRuling)
    (SO3_object : MuntahaRuling → ParentsMayPrevent)

    -- [الروايات H1–H4 و N1: ثبوت حجية H1، وسقوط حجية الأخبار العامّية H2–H4 بقاعدة عامة]
    (H1 : Content h1) (H2 : Content h2) (H3 : Content h3) (H4 : Content h4)
    (h1_to_hujja : Content h1 → Hujja h1)
    (h2_ammi : AmmiSource h2) (h3_ammi : AmmiSource h3) (h4_ammi : AmmiSource h4)
    (N1 : ∀ h : Hadith, Content h → AmmiSource h → ¬ Hujja h)
    (H1234_prevent : Hujja h1 ∨ Hujja h2 ∨ Hujja h3 ∨ Hujja h4 → ParentsMayPrevent)

    -- [C1: مسالك المستدل لإثبات وجوب الاستئذان المسبق، وحصر المخصّص في الأدلة الثلاثة المذكورة]
    (C1 : Hujja h4 ∨ ConsensusOnPermission ∨ SO3PermClaimHolds ∨ SO4PermClaimHolds →
      PermissionRequired ∧ ParentsMayPrevent)
    (C1_spec : SpecificEvidenceRestriction PermissionRequired ↔
      Hujja h4 ∨ ConsensusOnPermission ∨ SA1ProvesPermission)

    -- [Res1: معقد الإجماع المنقول يثبت ولاية المنع ويحتمل إرادتها فقط، فيسقط به الإجماع على الإذن]
    (Res1_core        : ReportedConsensus → ParentsMayPrevent ∧ OpenToPreventionOnly)
    (Res1_blocks_cons : OpenToPreventionOnly → ¬ ConsensusOnPermission)

    -- [SA1 & Ist1: تقديم فرض العين على فرض الكفاية يثبت طاعة الأبوين ومنعهما ولا يقتضي الإذن المسبق]
    (SA1_fard_ayn    : FardAyn ObeyParents)
    (SA1_kifaya      : FardKifaya Jihad)
    (SA1_rule        : ∀ a b : Prop, FardAyn a ∧ FardKifaya b → a)
    (obey_to_prevent : ObeyParents → ParentsMayPrevent)
    (Ist1_no_perm    : ObeyParents → ¬ SA1ProvesPermission)

    -- [Cond1 → R1 / R2: الترديد الأصولي دائر مدار تمامية الإجماع المزبور]
    (R1_rule : ConsensusOnPermission → PermissionRequired)
    (R2_rule : ¬ ConsensusOnPermission → ¬ PermissionRequired)

    -- [Ob1: معنى اعتبار الإذن أنه يأثم بالخروج دونه ولو مع عدم العلم والنهي]
    (Ob1_meaning : PermissionRequired ↔ ExitWithoutPermissionIsSin)

    -- [Fd1: أصالة البراءة — ما لا دليل عليه فهو منتفٍ]
    (fd1_rule : ∀ p : Prop, ¬ HasProof p → ¬ p)

    -- [Res2: عموم أدلة الجهاد — عند عدم المخصّص ينتفي الدليل على التقييد والإثم]
    (gen_jihad : GeneralEvidence PermissionRequired)
    (res2_rule : ∀ a : Prop, GeneralEvidence a ∧ ¬ SpecificEvidenceRestriction a → ¬ HasProof a)

    -- [SO5: ظاهر المصنف والفاضل ويحيى بن سعيد والشهيدين والكركي في الاقتصار على المنع]
    (SO5 : SO5Jurists)
    (SO5_object : SO5Jurists → ParentsMayPrevent ∧ ¬ PermissionRequired) :

    ParentsMayPrevent ∧ ¬ PermissionRequired := by

  -- 1. إثبات سلطنة المنع المتفق عليها (ParentsMayPrevent) عبر الطرق المستقلة
  have prevent_SO1  : ParentsMayPrevent := SO1_object SO1
  have prevent_Res1 : ParentsMayPrevent := (Res1_core SO2).1
  have prevent_SO3  : ParentsMayPrevent := SO3_object SO3
  have prevent_SO5  : ParentsMayPrevent := (SO5_object SO5).1

  -- طريق H1 (من H1 ∨ H2 ∨ H3 ∨ H4)
  have h1_hujja : Hujja h1 := h1_to_hujja H1
  have prevent_H1 : ParentsMayPrevent := H1234_prevent (Or.inl h1_hujja)

  -- طريق SA1: تقديم فرض العين (ObeyParents) على فرض الكفاية (Jihad)
  have h_obey : ObeyParents := SA1_rule ObeyParents Jihad ⟨SA1_fard_ayn, SA1_kifaya⟩
  have prevent_SA1 : ParentsMayPrevent := obey_to_prevent h_obey

  -- 2. إبطال المسالك الثلاثة الداعمة لوجوب الإذن المسبق:
  -- (أ) إبطال H2 و H3 و H4 بـ N1 (عامّية الخبر)
  have not_hujja_h2 : ¬ Hujja h2 := N1 h2 H2 h2_ammi
  have not_hujja_h3 : ¬ Hujja h3 := N1 h3 H3 h3_ammi
  have not_hujja_h4 : ¬ Hujja h4 := N1 h4 H4 h4_ammi

  -- (ب) إبطال تمامية الإجماع على الإذن بـ Res1 (احتمال معقد الإجماع لإرادة ولاية المنع)
  have not_cons_perm : ¬ ConsensusOnPermission :=
    Res1_blocks_cons (Res1_core SO2).2

  -- (ج) إبطال اقتضاء SA1 لاعتبار الإذن بـ Ist1
  have not_sa1_perm : ¬ SA1ProvesPermission :=
    Ist1_no_perm h_obey

  -- 3. استنتاج انتفاء المخصّص من إبطال الأدلة الثلاثة عبر C1_spec
  have no_spec_perm : ¬ SpecificEvidenceRestriction PermissionRequired := by
    intro h_spec
    rcases C1_spec.mp h_spec with h_h4 | h_cons | h_sa1
    · exact not_hujja_h4 h_h4
    · exact not_cons_perm h_cons
    · exact not_sa1_perm h_sa1

  -- 4. إبطال وجوب الإذن المسبق (¬ PermissionRequired) بـ Res2 (عموم الأدلة) و Fd1 (البراءة) و Ob1:
  -- المسار الأول (Res2 + Fd1 على PermissionRequired)
  have no_proof_perm : ¬ HasProof PermissionRequired :=
    res2_rule PermissionRequired ⟨gen_jihad, no_spec_perm⟩
  have not_perm_via_res2_fd1 : ¬ PermissionRequired :=
    fd1_rule PermissionRequired no_proof_perm

  -- المسار الثاني (Ob1 بـ Res2 و Fd1: إبطال ExitWithoutPermissionIsSin بعموم الأدلة والبراءة ثم إسقاط الإذن بفساد اللازم)
  have h_ob1_eq : PermissionRequired = ExitWithoutPermissionIsSin :=
    propext Ob1_meaning
  have no_spec_sin : ¬ SpecificEvidenceRestriction ExitWithoutPermissionIsSin := by
    rw [← h_ob1_eq]; exact no_spec_perm
  have gen_jihad_sin : GeneralEvidence ExitWithoutPermissionIsSin := by
    rw [← h_ob1_eq]; exact gen_jihad
  have no_proof_sin : ¬ HasProof ExitWithoutPermissionIsSin :=
    res2_rule ExitWithoutPermissionIsSin ⟨gen_jihad_sin, no_spec_sin⟩
  have not_sin : ¬ ExitWithoutPermissionIsSin :=
    fd1_rule ExitWithoutPermissionIsSin no_proof_sin
  have not_perm_via_ob1 : ¬ PermissionRequired :=
    fun h_perm => not_sin (Ob1_meaning.mp h_perm)

  -- المسار الثالث (R2 الشرطي) و المسار الرابع (SO5 التعضيدي)
  have not_perm_via_r2  : ¬ PermissionRequired := R2_rule not_cons_perm
  have not_perm_via_so5 : ¬ PermissionRequired := (SO5_object SO5).2

  -- 5. إبطال قولي الخصم في C1 (SO3 و SO4) بعد ثبوت ¬ PermissionRequired
  have not_so3_perm : ¬ SO3PermClaimHolds :=
    fun h_so3 => not_perm_via_ob1 (C1 (Or.inr (Or.inr (Or.inl h_so3)))).1
  have not_so4_perm : ¬ SO4PermClaimHolds :=
    fun h_so4 => not_perm_via_ob1 (C1 (Or.inr (Or.inr (Or.inr h_so4)))).1

  -- النتيجة النهائية (Q1 & R2): ثبوت سلطنة المنع ونفي وجوب الإذن المسبق
  exact ⟨prevent_H1, not_perm_via_ob1⟩
--------------------------------------------------------------------------------------------------------------
-- ============================================================================
-- المبرهنة الثانية: إشكال عموم وجوب الطاعة، نقض دعوى العقوق، وتناقض المنتهى (الصفوف 25–35: Cl1 إلى SO8)
-- ============================================================================

section AbsoluteObedience_Theorem2

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Action : Type}
variable {Travel : Type}

-- Cl1, Res3: إشكال عموم وجوب الطاعة (كالسيد والعبد) لعدم دليل معتد به
variable {AbsoluteObedience   : Prop}
variable {HasReliableEvidence : Prop → Prop}

-- Cl2, JI1, Res4, SO6, H5: المخالفة، البر، العقوق، والتضاد اللغوي
variable {Disobey    : Action → Prop}
variable {Birr       : Action → Prop}
variable {Uquq       : Action → Prop}
variable {Contraries : (Action → Prop) → (Action → Prop) → Prop} -- Res4: علاقة التضاد

variable {LexiconsSayUquqContraryToBirr : Prop} -- SO6: القاموس المحيط، النهاية، المصباح المنير، مجمع البحرين
variable {H5Says                        : Prop} -- H5: متن رواية صلاة الجماعة
variable {H5Hujja                       : Prop} -- حجية رواية H5 (فصل المتن عن الحجية)

-- SO7, Cr1, SO8: الأسفار غير المتعينة (الجهاد مقابل سفر العلم والتجارة)
variable {t_jihad         : Travel}
variable {t_trade         : Travel}
variable {IsTradeOrStudy  : Travel → Prop}
variable {IsJihad         : Travel → Prop}
variable {IsNonAyniTravel : Travel → Prop} -- السفر غير المتعين (مباح، مندوب، واجب كفائي)
variable {ObeyParents     : Travel → Prop} -- وجوب طاعة الأبوين عند المنع في السفر


-- 2. (أ) إبطال عموم وجوب الطاعة المطلقة ونقض دعوى أن مطلق المخالفة عقوق (Cl1 إلى H5)
theorem Theorem2_AbsoluteObedience
    -- Cl1 & Res3: الطاعة المطلقة تحتاج دليلاً معتداً به، ومستند الخصم الوحيد هو دعوى Cl2
    (cl1_needs_evidence  : AbsoluteObedience → HasReliableEvidence AbsoluteObedience)
    (cl1_evidence_source : HasReliableEvidence AbsoluteObedience → (∀ a : Action, Disobey a → Uquq a))

    -- SO6 → Res4: شهادة المعاجم أن العقوق ضد البر، والضدّان يقبلان الواسطة
    (h_so6_lexicons            : LexiconsSayUquqContraryToBirr)
    (res4_lexicons_to_contrary : LexiconsSayUquqContraryToBirr → Contraries Uquq Birr)
    (contrary_has_middle :
      ∀ P Q : Action → Prop, Contraries P Q → ∃ a : Action, Disobey a ∧ ¬ P a ∧ ¬ Q a)

    -- H5: خبر صلاة الجماعة («لا بأس» بمن يخالف أبويه) كدليل مستقل على وجود مخالفة ليست بعقوق
    (h5_says                     : H5Says)
    (h5_to_hujja                 : H5Says → H5Hujja)
    (h5_gives_acceptable_disobey : H5Hujja → ∃ a : Action, Disobey a ∧ ¬ Uquq a) :

    ¬ AbsoluteObedience ∧ ¬ (∀ a : Action, Disobey a → Uquq a) := by

  -- 1. JI1 (إبطال دعوى Cl2 أن مطلق المخالفة عقوق) بطريقين مستقلين:
  -- المسار الأول (SO6 → Res4): إثبات التضاد اللغوي من المعاجم، ثم وجود واسطة ليست بعقوق ولا بِرّ
  have h_res4_contrary : Contraries Uquq Birr :=
    res4_lexicons_to_contrary h_so6_lexicons

  have h_ji1_via_res4 : ¬ (∀ a : Action, Disobey a → Uquq a) := by
    intro h_cl2
    rcases contrary_has_middle Uquq Birr h_res4_contrary with ⟨a, h_dis, h_not_uquq, _⟩
    exact h_not_uquq (h_cl2 a h_dis)

  -- المسار الثاني (H5): رواية صلاة الجماعة كشاهد مستقل على وجود مخالفة للأبوين ليست بعقوق
  have h_ji1_via_h5 : ¬ (∀ a : Action, Disobey a → Uquq a) := by
    intro h_cl2
    rcases h5_gives_acceptable_disobey (h5_to_hujja h5_says) with ⟨a, h_dis, h_not_uquq⟩
    exact h_not_uquq (h_cl2 a h_dis)

  -- 2. Res3 → Cl1: استنتاج عدم الدليل المعتد به من إبطال Cl2، ثم إبطال عموم وجوب الطاعة المطلقة
  have h_res3_no_evidence : ¬ HasReliableEvidence AbsoluteObedience :=
    fun h_ev => h_ji1_via_h5 (cl1_evidence_source h_ev)

  have h_not_cl1 : ¬ AbsoluteObedience :=
    fun h_abs => h_res3_no_evidence (cl1_needs_evidence h_abs)

  exact ⟨h_not_cl1, h_ji1_via_h5⟩


-- 2. (ب) Cr1: كشف التناقض الصوري بين SA1 و SO7 في كلام المنتهى مع فرض عدم تعيّن سفر العلم/التجارة
theorem Cr1_MuntahaContradiction
    (h_trade          : IsTradeOrStudy t_trade)
    (h_trade_non_ayni : IsNonAyniTravel t_trade) -- «مع فرض عدم تعيّن السفر المزبور عليه»
    (SA1_muntaha      : ∀ t : Travel, IsNonAyniTravel t → ObeyParents t)
    (SO7_muntaha      : (∀ t : Travel, IsTradeOrStudy t → ¬ ObeyParents t) ∧
                        (∀ t : Travel, IsJihad t → ObeyParents t)) :
    False := by
  have h_obey     : ObeyParents t_trade   := SA1_muntaha t_trade h_trade_non_ayni
  have h_not_obey : ¬ ObeyParents t_trade := SO7_muntaha.1 t_trade h_trade
  exact h_not_obey h_obey


-- 2. (ج) SO8: التزام بعض العلماء (الشهيد الثاني في المسالك) عدم الفرق بين الجهاد وغيره من الأسفار غير المتعينة
theorem SO8_NoDifferenceBetweenTravels
    (SA1_muntaha      : ∀ t : Travel, IsNonAyniTravel t → ObeyParents t)
    (h_jihad_non_ayni : IsNonAyniTravel t_jihad)
    (h_trade_non_ayni : IsNonAyniTravel t_trade) :
    ObeyParents t_jihad ↔ ObeyParents t_trade := by
  exact ⟨fun _ => SA1_muntaha t_trade h_trade_non_ayni,
         fun _ => SA1_muntaha t_jihad h_jihad_non_ayni⟩

end AbsoluteObedience_Theorem2

---------------------------------------------------------------------------------------------------

-- ============================================================================
-- المبرهنة الثالثة: حكم الأبوين الكافرين (الصفوف 36–47: P1 إلى Ist4)
-- ============================================================================

section KafirParents_Theorem3

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Rule : Type}
variable {jihadRule       : Rule} -- عموم أدلة الجهاد
variable {obeyParentsRule : Rule} -- عموم أدلة طاعة الأبوين والبر

-- P1: فرض المسألة (كون الأبوين كافرين)
variable {KafirParents : Prop}

-- قاعدة العموم والخصوص من وجه (Res5 & Res6)
variable {Umum         : Rule → Prop} -- كون الدليل عامّاً (عموم الأدلة)
variable {HasObjection : Rule → Prop} -- ورود مانع/إشكال على أحد العمومين
variable {Prioritized  : Rule → Prop} -- ترجيح أحد العمومين على الآخر في مادة الاجتماع

-- المرجّحات والإشكالات الواردة على عموم الطاعة (SO11, SA2, Ist4)
variable {HasWilaya            : Prop} -- ولاية الأبوين الكافرين على المسلم
variable {PropheticSirah       : Prop} -- SO11: سيرة النبي ﷺ والصحابة
variable {CanFight             : Prop} -- SA2: جواز قتلهما في الجهاد (الأولوية)
variable {GoodCompanionshipCmd : Prop} -- Ist4: الأمر بمصاحبتهما في الدنيا بالمعروف
variable {SA2UnderScrutiny     : Prop} -- Ist4: كون استدلال SA2 لا يخلو من نظر

-- R3, Ist3: الحكم الشرعي النهائي
variable {PermissionRequired : Prop} -- R3: لم يعتبر إذنهما في الجهاد
variable {DisobeyForbidden   : Prop} -- Ist3: بل ولا يحرم مخالفتهما فيه

-- SO9, SO10, Cl3: أقوال العلماء والمخالفين
variable {SO9_ShaykhAndFadil    : Prop} -- SO9: تصريح الشيخ والفاضل وغيرهما
variable {SO10_ClassicalJurists : Prop} -- SO10: إطلاق المصنف والوسيلة والفاضل ويحيى والشهيد والكركي
variable {Cl3_RawdahClaim       : Prop} -- Cl3: قول الروضة بعدم اشتراط إسلامهما
variable {NuriClaim             : Prop} -- SO9: خلافاً للمحكي عن النوري


-- 2. المبرهنة الثالثة (P1 إلى Ist4)
theorem Theorem3_KafirParents
    -- P1: كون الأبوين كافرين
    (h_kafir : KafirParents)

    -- عموم الأدلة: وجود عمومين متعارضين (عموم أدلة الجهاد وعموم أدلة طاعة الأبوين)، وسلامة عموم الجهاد من المانع
    (jihad_umum   : Umum jihadRule)
    (obey_umum    : Umum obeyParentsRule)
    (jihad_no_obj : ¬ HasObjection jihadRule)

    -- الإشكالان الواردان على عموم طاعة الأبوين الكافرين (SA2 و SO11):
    -- (1) كونهما كافرين ينفي الولاية على المسلم
    (kafir_no_wilaya        : KafirParents → ¬ HasWilaya)
    -- (2) السيرة النبوية → جواز قتلهما (الأولوية) → انتفاء الولاية
    (h_sirah                : PropheticSirah)
    (sirah_to_can_fight     : PropheticSirah → KafirParents → CanFight)
    (can_fight_to_no_wilaya : CanFight → ¬ HasWilaya)
    -- انتفاء الولاية يشكّل مانعاً على عموم طاعة الأبوين
    (no_wilaya_objects_obey : ¬ HasWilaya → HasObjection obeyParentsRule)

    -- قاعدة العموم والخصوص من وجه (Res5 + Res6 — كبرى عامة):
    -- إذا تعارض عمومان، وسَلِم الأول من المانع وورد المانع على الثاني، قُدِّم الأول
    (umum_khusus_min_wajh :
      ∀ r1 r2 : Rule, Umum r1 → Umum r2 → ¬ HasObjection r1 → HasObjection r2 → Prioritized r1)
    (prioritized_jihad_ruling :
      Prioritized jihadRule → ¬ PermissionRequired ∧ ¬ DisobeyForbidden)

    -- SO9, SO10: تصريح الشيخ والفاضل وإطلاق الأصحاب (طريقان تعضيديان بـ ∨)
    (so9  : SO9_ShaykhAndFadil)
    (so10 : SO10_ClassicalJurists)
    (so9_so10_rule :
      SO9_ShaykhAndFadil ∨ SO10_ClassicalJurists →
      ¬ PermissionRequired ∧ ¬ DisobeyForbidden)

    -- Ist4: الاستدراك على SA2 بالأمر بالمصاحبة في الدنيا بالمعروف
    (ist4_good_comp : GoodCompanionshipCmd)
    (ist4_scrutiny  : GoodCompanionshipCmd → SA2UnderScrutiny)

    -- Cl3 & Nuri: دعوى عدم اشتراط الإسلام في الروضة وخلاف النوري (KafirParents → PermissionRequired)
    (cl3_claim  : Cl3_RawdahClaim → (KafirParents → PermissionRequired))
    (nuri_claim : NuriClaim → (KafirParents → PermissionRequired)) :

    -- النتيجة: ترجيح الجهاد + R3 + Ist3 + JF1 (ضعف Cl3) + رد خلاف النوري
    Prioritized jihadRule ∧
    ¬ PermissionRequired ∧
    ¬ DisobeyForbidden ∧
    ¬ Cl3_RawdahClaim ∧
    ¬ NuriClaim := by

  -- 1. إثبات الإشكالين الواردين على عموم طاعة الأبوين الكافرين (انتفاء الولاية بطريقين):
  -- الطريق الأول: كونهما كافرين فلا ولاية لهما على المسلم
  have no_wilaya_1 : ¬ HasWilaya := kafir_no_wilaya h_kafir

  -- الطريق الثاني: السيرة النبوية (SO11) → جواز قتلهما (CanFight) → انتفاء الولاية
  have h_can_fight : CanFight    := sirah_to_can_fight h_sirah h_kafir
  have no_wilaya_2 : ¬ HasWilaya := can_fight_to_no_wilaya h_can_fight

  -- ترتّب المانع على عموم طاعة الأبوين (من كلا الطريقين)
  have h_obj_obey_1 : HasObjection obeyParentsRule :=
    no_wilaya_objects_obey no_wilaya_1
  have h_obj_obey_2 : HasObjection obeyParentsRule :=
    no_wilaya_objects_obey no_wilaya_2

  -- 2. تطبيق القاعدة العامة للعموم والخصوص من وجه (Res5 + Res6): تقديم عموم الجهاد على عموم الطاعة
  have h_jihad_prio : Prioritized jihadRule :=
    umum_khusus_min_wajh jihadRule obeyParentsRule jihad_umum obey_umum jihad_no_obj h_obj_obey_1

  -- 3. استنتاج R3 و Ist3 بطريق ترجيح عموم الجهاد وتعضيد SO9 و SO10
  have r3_via_prio : ¬ PermissionRequired ∧ ¬ DisobeyForbidden :=
    prioritized_jihad_ruling h_jihad_prio
  have r3_via_so9  : ¬ PermissionRequired ∧ ¬ DisobeyForbidden :=
    so9_so10_rule (Or.inl so9)
  have r3_via_so10 : ¬ PermissionRequired ∧ ¬ DisobeyForbidden :=
    so9_so10_rule (Or.inr so10)

  -- 4. Ist4: تسجيل النظر في استدلال SA2 لأجل الأمر بالمصاحبة بالمعروف
  have h_ist4 : SA2UnderScrutiny := ist4_scrutiny ist4_good_comp

  -- 5. JF1: إبطال دعوى الروضة (Cl3) وخلاف النوري (SO9)
  have not_cl3 : ¬ Cl3_RawdahClaim :=
    fun h_cl3 => r3_via_prio.1 (cl3_claim h_cl3 h_kafir)

  have not_nuri : ¬ NuriClaim :=
    fun h_nuri => r3_via_prio.1 (nuri_claim h_nuri h_kafir)

  exact ⟨h_jihad_prio, r3_via_prio.1, r3_via_prio.2, not_cl3, not_nuri⟩

end KafirParents_Theorem3

--------------------------------------------------------------------------------------------------------

variable {Action : Type} {Jihad : Action}
variable {WajibFromGod RequiresCreatureObedience RequiresParentsObedience PermissionRequired : Action → Prop}
variable {ParentsMayPrevent : Action → Prop}
variable {FadilAdmitsR4 SO10_Consensus : Prop}

theorem R4_Jihad_Mutayyan
    (P2 : WajibFromGod Jihad)
    -- Res6: لا طاعة لمخلوق في معصية الخالق، وكذا في جميع الواجبات
    (Res6 : ∀ a, WajibFromGod a → ¬RequiresCreatureObedience a)
    -- [implicit]: الأبوان من المخلوقين، فسقوط طاعة المخلوق يسقط طاعتهما
    (parents_are_creatures :
      ∀ a, ¬RequiresCreatureObedience a → ¬RequiresParentsObedience a)
    -- [implicit]: نفي وجوب الاستئذان ("من غير استئذان")
    (no_obedience_no_permission :
      ∀ a, ¬RequiresParentsObedience a → ¬PermissionRequired a)
    -- [implicit]: نفي حق المنع لنهيهما ("بل ومع المخالفة")
    (no_obedience_no_prevention :
      ∀ a, ¬RequiresParentsObedience a → ¬ParentsMayPrevent a)
    -- SO11: اعتراف الفاضل بالحكم
    (so11 : FadilAdmitsR4)
    (SO11_object : FadilAdmitsR4 → ¬PermissionRequired Jihad ∧ ¬ParentsMayPrevent Jihad)
    -- SO10: دعوى نفي الخلاف (الإجماع)
    (so10 : SO10_Consensus)
    (SO10_rule : SO10_Consensus → ¬PermissionRequired Jihad ∧ ¬ParentsMayPrevent Jihad) :
    -- R4: النتيجة المطلوبة
    ¬PermissionRequired Jihad ∧ ¬ParentsMayPrevent Jihad := by
  -- 1. Res6: نفي طاعة المخلوق في واجبات الله
  have no_creature := Res6 Jihad P2
  -- 2. إلحاق طاعة الأبوين بطاعة المخلوق
  have no_parents  := parents_are_creatures Jihad no_creature
  -- 3. استخراج شقي الحكم (نفي الاستئذان ونفي حق المنع)
  have r_res6 : ¬PermissionRequired Jihad ∧ ¬ParentsMayPrevent Jihad :=
    ⟨no_obedience_no_permission Jihad no_parents,
     no_obedience_no_prevention Jihad no_parents⟩
  -- 4. تأكيد الحكم بنصوص الفاضل وإجماع الأصحاب
  have _r_so11 := SO11_object so11
  have _r_so10 := SO10_rule so10
  -- 5. النتيجة النهائية
  exact r_res6

---------------------------------------------------------------------------------------------------------

section EnslavedParents_Theorem5

-- 1. الأنطولوجيا والمتغيرات الأساسية
variable {Parents : Type}
variable {slaveParents : Parents}
variable {freeParents  : Parents}

-- P3, R5, Res8: كون الأبوين مملوكين وإلحاقهما بالحرين لعموم الأدلة
variable {IsSlave                  : Parents → Prop}
variable {ParentsMayPrevent        : Parents → Prop}
variable {GeneralEvidenceParents   : Prop}
variable {SpecialExclusionForSlave : Prop}

-- I1, Cr2: التمييز بين الولاية الشرعية وبين وجوب الطاعة والبر
variable {UnderGuardianship : Parents → Prop} -- I1: كونهما مولّى عليهما
variable {HasWilaya         : Parents → Prop} -- I1: ثبوت الولاية الشرعية
variable {MustObey          : Parents → Prop} -- Cr2: وجوب الطاعة والبر

-- R5, SO14, Cl4: أقوال العلماء والمخالف
variable {SO14_ShaykhAndShahidThani : Prop} -- R5 & SO14: ظاهر الشيخ وصريح ثاني الشهيدين
variable {Cl4_MasalikExclusionClaim : Prop} -- Cl4: حكاية قول بالعدم في المسالك


-- 2. المبرهنة الخامسة (P3 إلى Cr2)
theorem Theorem5_EnslavedParents
    -- P3: كون الأبوين مملوكين، مع ثبوت حق المنع للحرّين
    (p3_slave       : IsSlave slaveParents)
    (h_free_prevent : ParentsMayPrevent freeParents)

    -- Res8: عموم الأدلة مع عدم المخصّص يثبت وجوب طاعة الأبوين المملوكين ومنعهما كالحرّين
    (res8_gen     : GeneralEvidenceParents)
    (res8_no_excl : ¬ SpecialExclusionForSlave)
    (res8_obey    : GeneralEvidenceParents → ¬ SpecialExclusionForSlave →
                      ∀ p : Parents, IsSlave p → MustObey p)
    (obey_implies_prevent : ∀ p : Parents, MustObey p → ParentsMayPrevent p)

    -- SO14: ظاهر الشيخ وصريح الشهيد الثاني (طريق تعضيدي)
    (so14      : SO14_ShaykhAndShahidThani)
    (so14_rule : SO14_ShaykhAndShahidThani → ParentsMayPrevent slaveParents)

    -- I1: المقدمة المسلّمة في التوجيه (المملوكان مولّى عليهما فلا ولاية لهما)، دون افتراض جسر الخلط (¬HasWilaya → ¬MustObey)
    (i1_under_guard : ∀ p : Parents, IsSlave p → UnderGuardianship p)
    (i1_no_wilaya   : ∀ p : Parents, UnderGuardianship p → ¬ HasWilaya p)

    -- Cl4: القول المحكي بالعدم في المسالك
    (cl4_claim : Cl4_MasalikExclusionClaim → ¬ ParentsMayPrevent slaveParents) :

    -- النتيجة: R5 (ثبوت المنع كالحرّين) + Cr2 (بطلان تلازم الولاية والطاعة) + إبطال Cl4
    ParentsMayPrevent slaveParents ∧
    (ParentsMayPrevent slaveParents ↔ ParentsMayPrevent freeParents) ∧
    ¬ (∀ p : Parents, ¬ HasWilaya p → ¬ MustObey p) ∧
    ¬ Cl4_MasalikExclusionClaim := by

  -- 1. R5 عبر Res8 (عموم الأدلة) وتعضيد SO14
  have h_must_obey : MustObey slaveParents :=
    res8_obey res8_gen res8_no_excl slaveParents p3_slave
  have h_r5_prevent : ParentsMayPrevent slaveParents :=
    obey_implies_prevent slaveParents h_must_obey
  have h_r5_via_so14 : ParentsMayPrevent slaveParents :=
    so14_rule so14

  -- كونهما كالحرّين في حق المنع
  have h_like_free : ParentsMayPrevent slaveParents ↔ ParentsMayPrevent freeParents :=
    ⟨fun _ => h_free_prevent, fun _ => h_r5_prevent⟩

  -- 2. I1 → Cr2: تسليم انتفاء الولاية لكونهما مولّى عليهما، ثم إبطال جسر التلازم لأن الطاعة غير الولاية
  have h_no_wilaya : ¬ HasWilaya slaveParents :=
    i1_no_wilaya slaveParents (i1_under_guard slaveParents p3_slave)
  have h_cr2_obey_neq_wilaya : ¬ (∀ p : Parents, ¬ HasWilaya p → ¬ MustObey p) := by
    intro h_i1_bridge
    exact h_i1_bridge slaveParents h_no_wilaya h_must_obey

  -- 3. إبطال القول المحكي بالعدم في المسالك (Cl4)
  have h_not_cl4 : ¬ Cl4_MasalikExclusionClaim :=
    fun h_cl4 => cl4_claim h_cl4 h_r5_prevent

  exact ⟨h_r5_prevent, h_like_free, h_cr2_obey_neq_wilaya, h_not_cl4⟩

end EnslavedParents_Theorem5

--------------------------------------------------------------------------------------------------------
section Grandparents_Theorem6

-- 1. المتغيرات والقضايا الأساسية
variable {Jihad                        : Prop}               -- أصل الجهاد (موضوع عموم الأدلة)
variable {AnnexGrandparents            : Prop}               -- P4: إلحاق الأجداد والجدات بالأبوين
variable {SO15_AnnexationClaim         : Prop}               -- SO15: قول الفاضل في التذكرة والشهيد الثاني في المسالك
variable {GeneralEvidence              : Prop → Prop}        -- Res9: عموم أدلة الشيء (عموم أدلة الجهاد)
variable {Restricts                    : Prop → Prop → Prop} -- كون القيد b مقيّداً للأصل a
variable {SpecificEvidenceRestriction  : Prop → Prop → Prop} -- قيام دليل مخصّص يقيّد a بـ b
variable {TextsRestrictedToParents     : Prop}               -- Res10: المستفاد من الكتاب والسنة وأكثر الفتاوى منع الأبوين
variable {SemanticExtensionToAncestors : Prop}               -- Res11: احتمال إرادة الأب فصاعداً والأم كذلك
variable {SO16_FakhrAndKaraki          : Prop}               -- SO16: خيرة الفخر والكركي عدم الإلحاق


-- 2. المبرهنة السادسة (P4 إلى SO16)
theorem Grandparents_Not_Annexed
    -- [SO15: دعوى التذكرة والمسالك بإلحاق الأجداد (دون افتراض صحتها لمنع التناقض)]
    (so15_claim : SO15_AnnexationClaim → AnnexGrandparents)

    -- [Res9: قاعدة عموم الأدلة (كبرى عامة) — إذا ثبت عموم الدليل لـ a، وكان b تقييداً له بلا دليل مخصّص، انتفى b]
    (res9_gen_jihad : GeneralEvidence Jihad)
    (res9_restricts : Restricts AnnexGrandparents Jihad)
    (res9_umum_rule :
      ∀ a b : Prop,
        GeneralEvidence a ∧ Restricts b a ∧ ¬ SpecificEvidenceRestriction a b → ¬ b)

    -- [Res10: المستفاد من الكتاب والسنة وأكثر الفتاوى منع الأبوين، فلا يثبت مخصّص للأجداد إلا بالتوسعة اللفظية]
    (res10_texts : TextsRestrictedToParents)
    (res10_spec_needs_ext :
      TextsRestrictedToParents →
      SpecificEvidenceRestriction Jihad AnnexGrandparents →
      SemanticExtensionToAncestors)

    -- [Res11: نفي الحمل على الأب فصاعداً والأم كذلك لكونه خلاف المنساق]
    (res11_khilaf_munsaq : ¬ SemanticExtensionToAncestors)

    -- [SO16: خيرة الفخر والكركي عدم الإلحاق]
    (so16      : SO16_FakhrAndKaraki)
    (so16_rule : SO16_FakhrAndKaraki → ¬ AnnexGrandparents) :

    -- النتيجة الفقهية (JF3): عدم إلحاق الأجداد والجدات
    ¬ AnnexGrandparents := by

  -- 1. [Res10 + Res11]: إثبات انتفاء الدليل المخصّص لإلحاق الأجداد بالجهاد (لأن النصوص في الأبوين، والتوسعة خلاف المنساق)
  have no_spec : ¬ SpecificEvidenceRestriction Jihad AnnexGrandparents :=
    fun h_spec => res11_khilaf_munsaq (res10_spec_needs_ext res10_texts h_spec)

  -- 2. [Res9 → JF3]: إعمال القاعدة العامة لعموم أدلة الجهاد لإثبات عدم الإلحاق
  have not_annex : ¬ AnnexGrandparents :=
    res9_umum_rule Jihad AnnexGrandparents ⟨res9_gen_jihad, res9_restricts, no_spec⟩

  -- 3. [SO16]: تعضيد النتيجة بفتوى الفخر والمحقق الكركي
  have so16_confirm : ¬ AnnexGrandparents :=
    so16_rule so16

  -- 4. [C2]: إثبات ضعف قول التذكرة والمسالك (SO15)
  have not_so15 : ¬ SO15_AnnexationClaim :=
    fun h_so15 => not_annex (so15_claim h_so15)

  exact not_annex

end Grandparents_Theorem6
---------------------------------------------------------------------------------------------------------

variable {HarmToFather HarmToMother HarmToBoth : Prop}
variable {UquqOrHarmToParent ParentsMayPrevent : Prop}
variable {no_dispute : Prop}

theorem Ist6_SingleParent_Simple
    -- Ist6: ترتب العقوق والإيذاء يوجب ثبوت المنع
    (ist6 : UquqOrHarmToParent → ParentsMayPrevent)

    -- انحلال العلة: إيذاء الأب أو الأم أو كلاهما عقوق وإيذاء
    (harm_cases : HarmToFather ∨ HarmToMother ∨ HarmToBoth → UquqOrHarmToParent)

    -- SO17: نفي الخلاف في هذا المبنى
    (so17 : no_dispute)
    (so17_no_dispute : no_dispute → UquqOrHarmToParent → ParentsMayPrevent) :

    -- النتيجة: ثبوت حق المنع بإيذاء أحدهما
    HarmToFather ∨ HarmToMother → ParentsMayPrevent := by

  intro h_either
  -- تأكيد نفي الخلاف واستهلاك SO17
  have so17_rule := so17_no_dispute so17

  -- تحويل إيذاء أحدهما إلى إحدى حالات العلة الثلاث
  have h_all_cases : HarmToFather ∨ HarmToMother ∨ HarmToBoth := by
    cases h_either with
    | inl h_father => exact Or.inl h_father
    | inr h_mother => exact Or.inr (Or.inl h_mother)

  -- استنتاج ترتب العقوق ثم ثبوت المنع
  exact ist6 (harm_cases h_all_cases)

-------------------------------------------------------------------------------------------------------

variable {FatherForbids MotherCommands : Prop}
variable {ConflictParentalOrders       : Prop}
variable {ParentalCommandsDrop         : Prop} -- تساقط مقتضى أمرهما الخاص
variable {JihadNotWajib                : Prop} -- الأصل: عدم وجوب الجهاد عيناً
variable {FatherHarmForbidden          : Prop} -- حرمة إيذاء الوالد الناهي (العقوق)
variable {ForbiddenJihad               : Prop} -- النتيجة: فالمنع (حرمة الخروج)

theorem Conflict_Parents_UserLogic
    -- 1. الفرض: اجتماع نهي الأب وأمر الأم
    (Cond2_forbid : FatherForbids)
    (Cond2_command : MotherCommands)

    -- 2. ولادة التعارض والتساقط
    (conflict_rule : FatherForbids ∧ MotherCommands → ConflictParentalOrders)
    (tasaqut_rule  : ConflictParentalOrders → ParentalCommandsDrop)

    -- 3. الرجوع للأصل بعد التساقط (الجهاد كفائي غير واجب عيناً)
    (asl_rule : ParentalCommandsDrop → JihadNotWajib)

    -- 4. حرمة العقوق (مخالفة نهي الأب إيذاء محرم)
    (harm_rule : FatherForbids → FatherHarmForbidden)

    -- 5. الموازنة: ما دام الجهاد غير واجب وإيذاء الأب محرم، فدفع المفسدة يوجب المنع
    (prioritize_rule : JihadNotWajib ∧ FatherHarmForbidden → ForbiddenJihad) :

    -- النتيجة: فالمنع (حرمة الخروج)
    ForbiddenJihad := by

  -- خطوة 1: ثبوت التعارض بين الأمرين
  have h_conflict : ConflictParentalOrders :=
    conflict_rule ⟨Cond2_forbid, Cond2_command⟩

  -- خطوة 2: تساقط وجوب امتثال الأمرين لتكافؤهما
  have h_drop : ParentalCommandsDrop :=
    tasaqut_rule h_conflict

  -- خطوة 3: الرجوع للأصل العملي (الجهاد ليس واجباً عيناً)
  have h_not_wajib : JihadNotWajib :=
    asl_rule h_drop

  -- خطوة 4: بقاء حرمة إيذاء الأب الناهي (العقوق)
  have h_harm : FatherHarmForbidden :=
    harm_rule Cond2_forbid

  -- خطوة 5: ترجيح دفع المفسدة على ما ليس بواجب ينتج حرمة الخروج
  exact prioritize_rule ⟨h_not_wajib, h_harm⟩
