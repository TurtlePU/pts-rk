(** Bounded paired-lookup invariant: accepted environment readbacks and both literal Get facts return an actual original ReadN entry certificate bounded by the stored entry budget. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedProgram.
Module ArithmeticEnvironmentReadbackLookupSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Record parameters:=EnvironmentReadbackParameters {
 env_bound:term;
 read_table:term;
 read_width:term;
 env_table:term;
 get_bound:term;
 syntax_table:term;
 syntax_width:term;
 get_table:term
}.
Definition map_parameters (f:term->term) P:=EnvironmentReadbackParameters (f (env_bound P)) (f (read_table P)) (f (read_width P)) (f (env_table P)) (f (get_bound P)) (f (syntax_table P)) (f (syntax_width P)) (f (get_table P)).
Lemma map_parameters_ext P f g (H:forall t,f t=g t) : map_parameters f P=map_parameters g P.
Proof. destruct P;unfold map_parameters;cbn;repeat rewrite H;reflexivity. Qed.
Lemma map_parameters_compose P f g : map_parameters f (map_parameters g P)=map_parameters (fun t=>f (g t)) P.
Proof. destruct P;reflexivity. Qed.
Lemma map_parameters_identity P : map_parameters (fun t=>t) P=P.
Proof. destruct P;reflexivity. Qed.
Definition rename_parameters f:=map_parameters (rename_term f).
Definition subst_parameters f:=map_parameters (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma up_parameters_rename n P f : rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply up_rename. Qed.
Lemma up_parameters_subst n P f : subst_parameters (lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lifted_up. Qed.
Lemma parameters_inst P t : subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply instantiate_shift_term|apply map_parameters_identity]. Qed.
Lemma parameters_assign n P a : subst_parameters (assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite map_parameters_compose;transitivity (map_parameters (fun x=>x) P);[apply map_parameters_ext;intro x;apply assign_up|apply map_parameters_identity]. Qed.
Lemma parameters_shift P f : rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply rename_shift. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold subst_parameters,rename_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.

Definition range P:=Add (env_bound P) (get_bound P).
Definition conditions P:=And
 (ArithmeticEnvironmentReadbackProgram.model (env_bound P) (read_table P) (read_width P) (env_table P) (Succ (env_bound P)))
 (ArithmeticHereditaryFacts.model (get_bound P) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P))).
Lemma conditions_rename P f : rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticEnvironmentReadbackProgram.model_rename,ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Definition environment_model G P (H:derives G (conditions P)) : derives G (ArithmeticEnvironmentReadbackProgram.model (env_bound P) (read_table P) (read_width P) (env_table P) (Succ (env_bound P))).
Proof. eapply and_left;exact H. Defined.
Definition lookup_model G P (H:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (get_bound P) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P))).
Proof. eapply and_right;exact H. Defined.
Definition reads P n E F b:=ArithmeticEnvironmentReadbackProgram.fact (env_table P) (Succ (env_bound P)) n E F b.
Definition lookup P E i t:=fact (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;t].
Definition readback P n t c v:=fact (read_table P) (read_width P) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;v].
Lemma reads_rename P n E F b f : rename_formula f (reads P n E F b)=reads (rename_parameters f P) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_rename;reflexivity. Qed.
Lemma reads_subst P n E F b f : subst_formula f (reads P n E F b)=reads (subst_parameters f P) (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold reads;rewrite ArithmeticEnvironmentReadbackProgram.fact_subst;reflexivity. Qed.
Lemma lookup_rename P E i t f : rename_formula f (lookup P E i t)=lookup (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f t).
Proof. unfold lookup;rewrite fact_rename;reflexivity. Qed.
Lemma lookup_subst P E i t f : subst_formula f (lookup P E i t)=lookup (subst_parameters f P) (subst_term f E) (subst_term f i) (subst_term f t).
Proof. unfold lookup;rewrite fact_subst;reflexivity. Qed.
Lemma readback_rename P n t c v f : rename_formula f (readback P n t c v)=readback (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f c) (rename_term f v).
Proof. unfold readback;rewrite fact_rename;reflexivity. Qed.
Lemma readback_subst P n t c v f : subst_formula f (readback P n t c v)=readback (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f c) (subst_term f v).
Proof. unfold readback;rewrite fact_subst;reflexivity. Qed.
Definition certificate P n b t v:=BEx b (readback (rename_parameters Datatypes.S P) (shift_term n) (shift_term t) (Var 0) (shift_term v)).
Lemma certificate_bounded P n b t v : bounded (certificate P n b t v).
Proof. apply bounded_ex,fact_bounded. Qed.
Lemma certificate_rename P n b t v f : rename_formula f (certificate P n b t v)=certificate (rename_parameters f P) (rename_term f n) (rename_term f b) (rename_term f t) (rename_term f v).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite readback_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma certificate_subst P n b t v f : subst_formula f (certificate P n b t v)=certificate (subst_parameters f P) (subst_term f n) (subst_term f b) (subst_term f t) (subst_term f v).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite readback_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P n b t v c (HC:derives G (Le c b)) (HR:derives G (readback P n t c v)) : derives G (certificate P n b t v).
Proof. apply (ex_intro _ _ c);unfold inst;cbn [subst_formula];rewrite readback_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption. Defined.
Definition input_equal G P n b t v u (HE:derives G (Eq t u)) (HR:derives G (certificate P n b t v)) : derives G (certificate P n b u v).
Proof.
 pose proof (eq_subst G t u (certificate (rename_parameters Datatypes.S P) (shift_term n) (shift_term b) (Var 0) (shift_term v))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D;exact (D HE HR).
Defined.
Definition point P E n F b i t v:=Imp (reads P n E F b) (Imp (lookup P E i t) (Imp (lookup P F i v) (certificate P n b t v))).
Definition at_code P E:=alls 6 (range P) (point (up_parameters 6 P) (up 6 E) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P E n F b i t v : bounded (point P E n F b i t v).
Proof. unfold point;do 3 (apply bounded_imp;[apply fact_bounded|]);apply certificate_bounded. Qed.
Lemma at_bounded P E : bounded (at_code P E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P E n F b i t v f : rename_formula f (point P E n F b i t v)=point (rename_parameters f P) (rename_term f E) (rename_term f n) (rename_term f F) (rename_term f b) (rename_term f i) (rename_term f t) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite reads_rename,!lookup_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P E n F b i t v f : subst_formula f (point P E n F b i t v)=point (subst_parameters f P) (subst_term f E) (subst_term f n) (subst_term f F) (subst_term f b) (subst_term f i) (subst_term f t) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite reads_subst,!lookup_subst,certificate_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

Definition use_at G P E n F b i t v (HP:derives G (at_code P E))
 (HE:derives G (reads P n E F b)) (HT:derives G (lookup P E i t)) (HV:derives G (lookup P F i v)) : derives G (certificate P n b t v).
Proof.
 pose (f:=fun z=>match z with 0=>v|1=>t|2=>i|3=>b|4=>F|_=>n end).
 assert (HB:forall z,z<6->derives G (Le (f z) (range P))).
 { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [F;i;v] 2 HV)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;t] 2 HT)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (get_table P) (Succ (get_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [E;i;t] 1 HT)|apply extend_left].
 - eapply transitive;[apply reflects;exact (field_bound G (env_table P) (Succ (env_bound P)) Context [n;E;F;b] 3 HE)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (env_table P) (Succ (env_bound P)) Context [n;E;F;b] 2 HE)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (env_table P) (Succ (env_bound P)) Context [n;E;F;b] 0 HE)|apply extend_right]. }
 pose proof (assigned 6 G (range P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HE) HT) HV).
Defined.

End ArithmeticEnvironmentReadbackLookupSyntax.
