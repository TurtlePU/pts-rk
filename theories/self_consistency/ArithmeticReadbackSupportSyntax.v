(** Bounded certificate existence retains an actual mass witness. The
    pointwise environment predicate is an induction invariant, not a new graph
    or an assumption of worker success. Its index guard is the actual length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
Module ArithmeticReadbackSupportSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.

Definition witness_limit C:=Add (code_limit C) (mass_limit C).
Definition supported C H V T n t c v s:=And
 (ArithmeticCertificateMassProgram.fact (carrier C) H c s)
 (ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.ReadN [n;t;c;v]).
Definition value C H V T n t v b c s:=And (Le s b) (supported C H V T n t c v s).
Definition certificate C H V T n t v b:=exists_block 2 (witness_limit C)
 (value (up 2 C) (up 2 H) (up 2 V) (up 2 T) (up 2 n) (up 2 t) (up 2 v) (up 2 b) (Var 1) (Var 0)).
Definition lookup M A E i t:=ArithmeticHereditaryFacts.fact A (Succ M) ArithmeticHereditaryProgram.EnvGet [E;i;t].
Definition point C H V T M A n k E F b i t v:=Imp (Le (Succ i) k)
 (Imp (lookup M A E i t) (Imp (lookup M A F i v) (certificate C H V T n t v b))).
Definition environment C H V T M A n k E F b:=alls 3 M
 (point (up 3 C) (up 3 H) (up 3 V) (up 3 T) (up 3 M) (up 3 A)
 (up 3 n) (up 3 k) (up 3 E) (up 3 F) (up 3 b) (Var 2) (Var 1) (Var 0)).

Lemma supported_bounded C H V T n t c v s : bounded (supported C H V T n t c v s).
Proof. apply bounded_and;[apply ArithmeticCertificateMassProgram.fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded]. Qed.
Lemma value_bounded C H V T n t v b c s : bounded (value C H V T n t v b c s).
Proof. apply bounded_and;[constructor|apply supported_bounded]. Qed.
Lemma certificate_bounded C H V T n t v b : bounded (certificate C H V T n t v b).
Proof. apply exists_bounded,value_bounded. Qed.
Lemma point_bounded C H V T M A n k E F b i t v : bounded (point C H V T M A n k E F b i t v).
Proof. apply bounded_imp;[constructor|do 2 (apply bounded_imp;[apply ArithmeticHereditaryFacts.fact_bounded|]);apply certificate_bounded]. Qed.
Lemma environment_bounded C H V T M A n k E F b : bounded (environment C H V T M A n k E F b).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma witness_limit_rename C f : rename_term f (witness_limit C)=witness_limit (rename_term f C).
Proof. unfold witness_limit;cbn [rename_term];rewrite code_limit_rename;reflexivity. Qed.
Lemma witness_limit_subst C f : subst_term f (witness_limit C)=witness_limit (subst_term f C).
Proof. unfold witness_limit;cbn [subst_term];rewrite code_limit_subst;reflexivity. Qed.
Lemma supported_rename C H V T n t c v s f : rename_formula f (supported C H V T n t c v s)=supported (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v) (rename_term f s).
Proof. unfold supported;cbn [rename_formula];rewrite ArithmeticCertificateMassProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename,carrier_rename;reflexivity. Qed.
Lemma supported_subst C H V T n t c v s f : subst_formula f (supported C H V T n t c v s)=supported (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v) (subst_term f s).
Proof. unfold supported,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticCertificateMassProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,carrier_subst;reflexivity. Qed.
Lemma value_rename C H V T n t v b c s f : rename_formula f (value C H V T n t v b c s)=value (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f b) (rename_term f c) (rename_term f s).
Proof. unfold value;cbn [rename_formula];rewrite supported_rename;reflexivity. Qed.
Lemma value_subst C H V T n t v b c s f : subst_formula f (value C H V T n t v b c s)=value (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f b) (subst_term f c) (subst_term f s).
Proof. unfold value;cbn [subst_formula];rewrite supported_subst;reflexivity. Qed.
Lemma certificate_rename C H V T n t v b f : rename_formula f (certificate C H V T n t v b)=certificate (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f t) (rename_term f v) (rename_term f b).
Proof. unfold certificate;rewrite block_rename,value_rename,witness_limit_rename,!up_rename;reflexivity. Qed.
Lemma certificate_subst C H V T n t v b f : subst_formula f (certificate C H V T n t v b)=certificate (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f t) (subst_term f v) (subst_term f b).
Proof. unfold certificate;rewrite ArithmeticGroundHornSyntax.block_subst,value_subst,witness_limit_subst,!lifted_up;reflexivity. Qed.
Lemma lookup_rename M A E i t f : rename_formula f (lookup M A E i t)=lookup (rename_term f M) (rename_term f A) (rename_term f E) (rename_term f i) (rename_term f t).
Proof. unfold lookup;rewrite ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma lookup_subst M A E i t f : subst_formula f (lookup M A E i t)=lookup (subst_term f M) (subst_term f A) (subst_term f E) (subst_term f i) (subst_term f t).
Proof. unfold lookup,ArithmeticHereditaryFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_rename C H V T M A n k E F b i t v f : rename_formula f (point C H V T M A n k E F b i t v)=point (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f M) (rename_term f A) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f b) (rename_term f i) (rename_term f t) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !lookup_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst C H V T M A n k E F b i t v f : subst_formula f (point C H V T M A n k E F b i t v)=point (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f M) (subst_term f A) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f b) (subst_term f i) (subst_term f t) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !lookup_subst,certificate_subst;reflexivity. Qed.
Lemma environment_rename C H V T M A n k E F b f : rename_formula f (environment C H V T M A n k E F b)=environment (rename_term f C) (rename_term f H) (rename_term f V) (rename_term f T) (rename_term f M) (rename_term f A) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold environment;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma environment_subst C H V T M A n k E F b f : subst_formula f (environment C H V T M A n k E F b)=environment (subst_term f C) (subst_term f H) (subst_term f V) (subst_term f T) (subst_term f M) (subst_term f A) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold environment;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.

Definition introduce G C H V T n t v b c s
 (BC:derives G (Le c (code_limit C))) (BS:derives G (Le s (mass_limit C)))
 (HB:derives G (Le s b)) (HF:derives G (supported C H V T n t c v s)) :
 derives G (certificate C H V T n t v b).
Proof.
 unfold certificate;eapply (witnesses _ 2 _ _ (fun i=>match i with 0=>s|_=>c end)).
 - intros [|[|i]] Hi;try lia;unfold witness_limit.
   + eapply transitive;[exact BS|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[exact BC|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite value_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;assumption.
Defined.
Definition from_supported G C H V T n t v b c s
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (BB:derives G (Le b (mass_limit C)))
 (HB:derives G (Le s b)) (HF:derives G (supported C H V T n t c v s)) :
 derives G (certificate C H V T n t v b).
Proof.
 assert (BS:derives G (Le s (mass_limit C))) by (eapply transitive;[exact HB|exact BB]).
 eapply introduce;[|exact BS|exact HB|exact HF].
 exact (fact_code G C H c s HM (and_left _ _ _ HF) BS).
Defined.
Definition use_environment G C H V T M A n k E F b i t v
 (HE:derives G (environment C H V T M A n k E F b))
 (HI:derives G (Le (Succ i) k))
 (HT:derives G (lookup M A E i t)) (HV:derives G (lookup M A F i v)) :
 derives G (certificate C H V T n t v b).
Proof.
 pose (f:=fun z=>match z with 0=>v|1=>t|_=>i end).
 assert (HB:forall z,z<3->derives G (Le (f z) M)).
 { intros [|[|[|z]]] Hz;try lia;unfold f;apply reflects;
   [exact (field_bound G A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [F;i;v] 2 HV)|
    exact (field_bound G A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;t] 2 HT)|
    exact (field_bound G A (Succ M) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;t] 1 HT)]. }
 pose proof (assigned 3 G M _ f HB HE) as D;rewrite point_subst,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HI) HT) HV).
Defined.
Definition certificate_t_equal G C H V T n t v b x (EQ:derives G (Eq t x))
 (HF:derives G (certificate C H V T n t v b)) : derives G (certificate C H V T n x v b).
Proof.
 pose proof (eq_subst G t x (certificate (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term n) (Var 0) (shift_term v) (shift_term b))) as D.
 unfold inst in D;rewrite !certificate_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition certificate_v_equal G C H V T n t v b x (EQ:derives G (Eq v x))
 (HF:derives G (certificate C H V T n t v b)) : derives G (certificate C H V T n t x b).
Proof.
 pose proof (eq_subst G v x (certificate (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term n) (shift_term t) (Var 0) (shift_term b))) as D.
 unfold inst in D;rewrite !certificate_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition certificate_b_equal G C H V T n t v b x (EQ:derives G (Eq b x))
 (HF:derives G (certificate C H V T n t v b)) : derives G (certificate C H V T n t v x).
Proof.
 pose proof (eq_subst G b x (certificate (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term n) (shift_term t) (shift_term v) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition certificate_n_equal G C H V T n t v b x (EQ:derives G (Eq n x))
 (HF:derives G (certificate C H V T n t v b)) : derives G (certificate C H V T x t v b).
Proof.
 pose proof (eq_subst G n x (certificate (shift_term C) (shift_term H) (shift_term V) (shift_term T) (Var 0) (shift_term t) (shift_term v) (shift_term b))) as D.
 unfold inst in D;rewrite !certificate_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition environment_E_equal G C H V T M A n k E F b x (EQ:derives G (Eq E x))
 (HF:derives G (environment C H V T M A n k E F b)) : derives G (environment C H V T M A n k x F b).
Proof.
 pose proof (eq_subst G E x (environment (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term M) (shift_term A) (shift_term n) (shift_term k) (Var 0) (shift_term F) (shift_term b))) as D.
 unfold inst in D;rewrite !environment_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition environment_F_equal G C H V T M A n k E F b x (EQ:derives G (Eq F x))
 (HF:derives G (environment C H V T M A n k E F b)) : derives G (environment C H V T M A n k E x b).
Proof.
 pose proof (eq_subst G F x (environment (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term M) (shift_term A) (shift_term n) (shift_term k) (shift_term E) (Var 0) (shift_term b))) as D.
 unfold inst in D;rewrite !environment_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
Definition environment_k_equal G C H V T M A n k E F b x (EQ:derives G (Eq k x))
 (HF:derives G (environment C H V T M A n k E F b)) : derives G (environment C H V T M A n x E F b).
Proof.
 pose proof (eq_subst G k x (environment (shift_term C) (shift_term H) (shift_term V) (shift_term T) (shift_term M) (shift_term A) (shift_term n) (Var 0) (shift_term E) (shift_term F) (shift_term b))) as D.
 unfold inst in D;rewrite !environment_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D EQ HF).
Defined.
End ArithmeticReadbackSupportSyntax.
Print Assumptions ArithmeticReadbackSupportSyntax.from_supported.
Print Assumptions ArithmeticReadbackSupportSyntax.use_environment.
