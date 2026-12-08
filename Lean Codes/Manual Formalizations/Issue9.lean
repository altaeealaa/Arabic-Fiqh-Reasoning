section Issue9
/-
variable {AbsentCreditor MustIntend : Prop}
variable {ConsensusReported ConsensusNotAttained ReportSuffices : Prop}
variable {DebtRemains IntendsRepay NoBlame : Prop}
variable {NotIntend LikeThief NotIntendInitial NotIntendContinuing : Prop}
variable {MayIndicateCorruption NoIntentAtLoan ThiefLoan ContractInvalid UseForbidden : Prop}
variable {GodHelps IntentShort HelpShort ObligationMayHold : Prop}
variable {Ahabb Conflicts PermitsNoIntent : Prop}
variable {IndicatesDislike ObligationMayBeIndicated : Prop}
variable {IsFaithRuling ResolveNeededForFollowing ResolveObligatory : Prop}
variable {Fd2Accepted SpecificGroundsSuffice : Prop}
variable {NotFoundInJurists NotListedAsCondition TreatedAsAnalogy : Prop}
variable {ConflictMayExist RestrictToLoan : Prop}-/
variable {ConsensusReported DebtRemains IntendToReturn Certainty Doubt NoGuilt Thief NotIntendInitial NotIntendContinuing AbsentCreditor : Prop}

theorem Claim1
    (consensus : ConsensusReported)
    (SO1: ConsensusReported → DebtRemains)
    (debt: DebtRemains → IntendToReturn)
    (hCertain : Certainty)
    (hDoubt : Doubt)
    (Fd1: Certainty ∧ Doubt → DebtRemains)
    (NoGuilt_case : NoGuilt)
    (H1: NoGuilt → IntendToReturn)
    (Res2 : ¬IntendToReturn → Thief)
    (Res2_guilt : Thief → ¬NoGuilt)
    (Res4 : (NotIntendInitial → Thief) ∧ (NotIntendContinuing → Thief)) :
    AbsentCreditor → IntendToReturn := by
    intro P1
    -- المسلك 1: الإجماع
    have so1 : DebtRemains := SO1 consensus
    have debt_via_so1 : IntendToReturn := debt so1
    -- المسلك 2: الاستصحاب
    have viaFd1 : DebtRemains := Fd1 ⟨hCertain, hDoubt⟩
    have debt_via_fd1 : IntendToReturn := debt viaFd1
    -- المسلك 3: صحيح زرارة
    have viaH1 : IntendToReturn := H1 NoGuilt_case
    -- المسلك 4: نصوص السرقة (عبر التناقض)
    have viaRes2 : IntendToReturn :=
      Classical.byContradiction (fun hn => Res2_guilt (Res2 hn) NoGuilt_case)
    -- الإغلاق بأي من البراهين الناتجة (كلها صحيحة ولها نفس النوع IntendToReturn):
    exact debt_via_fd1


theorem thief_narratives
    (H2 : ¬ IntendToReturn → Thief)             -- عدم النية يجعله سارقاً
    (Res6 : Thief → ContractInvalid)            -- كونه سارقاً يفسد العقد
    (R3 : ContractInvalid → UseForbidden)       -- فساد العقد يحرم التصرف
    (hLawfulUse : ¬ UseForbidden)               -- فرض إرادة التصرف المشروع (أو عدم حرمة التصرف)
    : IntendToReturn := by
  -- نثبت وجوب النية بالخُلف:
  apply Classical.byContradiction
  intro (hNotIntend : ¬ IntendToReturn)
  -- إذا لم ينوِ القضاء، سيتسلسل الحكم إلى حرمة التصرف:
  have hThief : Thief := H2 hNotIntend
  have hInvalid : ContractInvalid := Res6 hThief
  have hForbidden : UseForbidden := R3 hInvalid
  -- تناقض بين حرمة التصرف وجوازه:
  exact hLawfulUse hForbidden

variable (Hadith3 Targhib : Prop)
variable (ImamLoves : Prop)               -- H4: «أحبّ الرجل...»
variable (NonIntendPermitted : Prop)      -- جواز عدم النية (دعوى الاستحباب)
variable (Wujub : Prop)                   -- وجوب نية القضاء

theorem RP1_rebuttal_consistent
    (hH3 : Hadith3)
    (h3_targhib : Hadith3 → Targhib)
    (Res8 : Targhib → IntendToReturn)
    (hH4 : ImamLoves)
    (loves_to_targhib : ImamLoves → Targhib)
    (Res9 : ImamLoves → ¬NonIntendPermitted)
    (Res10 : ¬NonIntendPermitted → IntendToReturn) :
    IntendToReturn := by
  have hTarghib_H3 : Targhib := h3_targhib hH3
  have hTarghib_H4 : Targhib := loves_to_targhib hH4
  have wujub_via_targhib : IntendToReturn := Res8 hTarghib_H3
  have hNotPermitted : ¬NonIntendPermitted := Res9 hH4
  have wujub_via_rebuttal : IntendToReturn := Res10 hNotPermitted
  exact wujub_via_targhib

variable {Duty : Type}
variable {DebtRepayment : Duty}
variable {IsBroadTimeDuty : Duty → Prop}
variable {Azm : Prop → Prop}
variable {Accelerate FaithRuling FollowGodCommands : Prop}
variable {IntentionsInExpandedDuty IntendToReturn GodCommandsInBroadDuty : Prop}

theorem Fd2_claimant
    (h_debt : IsBroadTimeDuty DebtRepayment)
    (Fd2 : IntentionsInExpandedDuty → FaithRuling)
    (I1 : FaithRuling → FollowGodCommands)
    (GodCommands_in_broad : FollowGodCommands → GodCommandsInBroadDuty)
    (broadDuty : GodCommandsInBroadDuty → IsBroadTimeDuty DebtRepayment)
    (h_broad : ∀ (a : Duty) (b : Prop), IsBroadTimeDuty a → ¬Accelerate → Azm b)
    (h_noAccel : ¬Accelerate) :
    IntentionsInExpandedDuty → Azm IntendToReturn := by
  intro hInt
  have broad0 : IsBroadTimeDuty DebtRepayment := h_debt
  have faith : FaithRuling := Fd2 hInt
  have follow : FollowGodCommands := I1 faith
  have inBroad : GodCommandsInBroadDuty := GodCommands_in_broad follow
  have broad : IsBroadTimeDuty DebtRepayment := broadDuty inBroad
  have azm : ¬Accelerate → Azm IntendToReturn :=
    h_broad DebtRepayment IntendToReturn broad
  have noAcc : ¬Accelerate := h_noAccel
  exact azm noAcc

variable (IntentionsInExpandedDuty : Prop)
variable (NotFoundInJurists ContradictsJurists : Prop)
variable (NotListedAsCondition TreatedAsAnalogy : Prop)

theorem Fd2_rebuttal
    -- الشاهدان من كتب الفقهاء (Res12 و Res13)
    (h_not_listed : NotListedAsCondition)
    (h_analogy : TreatedAsAnalogy)
    -- الشاهدان يثبتان وجود المنافاة في كلامهم (Ist3)
    (Ist3 : NotListedAsCondition ∧ TreatedAsAnalogy → ContradictsJurists)
    -- لم يجدها محررة في كلامهم (Cr1)
    (h_not_found : NotFoundInJurists)
    (rebuttal_rule : NotFoundInJurists ∧ ContradictsJurists → ¬IntentionsInExpandedDuty) :
    ¬IntentionsInExpandedDuty := by
  have h_contradicts : ContradictsJurists := Ist3 ⟨h_not_listed, h_analogy⟩
  exact rebuttal_rule ⟨h_not_found, h_contradicts⟩


section Issue9Conflict

variable {FaithRuling FollowGodCommands GodCommandsInBroadDuty : Prop}
variable {IntentionsInExpandedDuty : Prop}
variable {NotFoundInJurists ContradictsJurists : Prop}
variable {NotListedAsCondition TreatedAsAnalogy : Prop}

theorem Fd2_contradiction
    (claimant_Res11 : FaithRuling)
    (claimant_I1 : FaithRuling → FollowGodCommands)
    (claimant_broad : FollowGodCommands → GodCommandsInBroadDuty)
    (bridge : GodCommandsInBroadDuty → IntentionsInExpandedDuty)
    -- reasons for y (Cr1: Fd2 not established)
    (rebuttal_not_listed : NotListedAsCondition)
    (rebuttal_analogy : TreatedAsAnalogy)
    (rebuttal_Ist3 : NotListedAsCondition ∧ TreatedAsAnalogy → ContradictsJurists)
    (rebuttal_not_found : NotFoundInJurists)
    (rebuttal_rule : NotFoundInJurists ∧ ContradictsJurists → ¬IntentionsInExpandedDuty) :
    False := by
  have follow : FollowGodCommands := claimant_I1 claimant_Res11
  have inBroad : GodCommandsInBroadDuty := claimant_broad follow
  have x : IntentionsInExpandedDuty := bridge inBroad
  have contra : ContradictsJurists := rebuttal_Ist3 ⟨rebuttal_not_listed, rebuttal_analogy⟩
  have y : ¬IntentionsInExpandedDuty := rebuttal_rule ⟨rebuttal_not_found, contra⟩
  exact y x

end Issue9Conflict

variable (CorruptionExtendsBeyondLoans SaleCorrupted LoanCorrupted : Prop)
variable (Thief IntendToReturn IntentionsInExpandedDuty : Prop)

theorem R5_and_R6_final_restriction
    -- 1. معطيات نصوص السرقة (H2 + Res6) التي تثبت فساد القرض:
    (h_no_intent : ¬IntendToReturn)
    (H2 : ¬IntendToReturn → Thief)
    (Res6 : Thief → LoanCorrupted)
    -- 2. معطى نقض القاعدة الأصولية العامة (نتيجة Fd2_rebuttal):
    (h_Fd2_refuted : ¬IntentionsInExpandedDuty)
    -- 3. قواعد التعدي والربط:
    (generalization_requires_Fd2 : CorruptionExtendsBeyondLoans → IntentionsInExpandedDuty)
    (sale_corruption_requires_extension : SaleCorrupted → CorruptionExtendsBeyondLoans) :
    -- النتيجة الثلاثية: نفي التعدي ∧ نفي فساد البيع ∧ ثبوت فساد القرض وحده
    ¬CorruptionExtendsBeyondLoans ∧ ¬SaleCorrupted ∧ LoanCorrupted := by
  -- أولاً: إعمال نصوص السرقة لإثبات فساد خصوص عقد القرض:

  have h_loan_corrupted : LoanCorrupted := Res6 (H2 h_no_intent)
  -- ثانياً: نفي تعدي الفساد لسائر العقود (R5) بسبب سقوط القاعدة العامة Fd2:
  have h_not_extends : ¬CorruptionExtendsBeyondLoans := by
    intro h_ext
    exact h_Fd2_refuted (generalization_requires_Fd2 h_ext)
  -- ثالثاً: نفي فساد البيع (R6) لانتفاء التعدي:
  have h_not_sale : ¬SaleCorrupted := by
    intro h_sale
    exact h_not_extends (sale_corruption_requires_extension h_sale)
  -- ختام البرهان: الجمع بين الأجزاء الثلاثة في سطر واحد:
  exact ⟨h_not_extends, h_not_sale, h_loan_corrupted⟩
