(** Shared remembered invariant for bounded properties of ORIGINAL typing.
    The signature contains only syntax and proved formula-action laws.
    Concrete instances provide every field; no semantic or typing closure
    assumption is part of this interface. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.
Module ArithmeticTypedFamilyInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallArguments.ArithmeticCallArguments
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticRememberedInvariant.ArithmeticRememberedInvariant
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Record signature:=Signature {
 schema_family:Type;
 schema_action:(term->term)->schema_family->schema_family;
 schema_ext:forall P f g,(forall t,f t=g t)->schema_action f P=schema_action g P;
 schema_comp:forall P f g,schema_action f (schema_action g P)=schema_action (fun t=>f (g t)) P;
 schema_id:forall P,schema_action (fun t=>t) P=P;
 schema_origin:schema_family->parameters;
 schema_origin_action:forall P f,schema_origin (schema_action f P)=map_parameters f (schema_origin P);
 schema_spec:schema_family->term->term->term->term->formula;
 schema_bounded:forall P k C t A,bounded (schema_spec P k C t A);
 schema_ren:forall P k C t A f,rename_formula f (schema_spec P k C t A)=
  schema_spec (schema_action (rename_term f) P) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A);
 schema_sub:forall P k C t A f,subst_formula f (schema_spec P k C t A)=
  schema_spec (schema_action (subst_term f) P) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A) }.
Section Invariant.
Variable S:signature.
Local Abbreviation family:=(schema_family S).
Local Abbreviation action:=(schema_action S).
Local Abbreviation origin:=(schema_origin S).
Local Abbreviation spec:=(schema_spec S).
Local Abbreviation spec_bounded:=(schema_bounded S).
Definition rename_family f P:=action (rename_term f) P.
Definition subst_family f P:=action (subst_term f) P.
Definition up_family n:=rename_family (fun i=>n+i).
Lemma origin_ren P f:origin (rename_family f P)=rename_parameters f (origin P).
Proof. apply schema_origin_action. Qed.
Lemma origin_sub P f:origin (subst_family f P)=subst_parameters f (origin P).
Proof. apply schema_origin_action. Qed.
Lemma spec_ren P k C t A f:rename_formula f (spec P k C t A)=
 spec (rename_family f P) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. apply schema_ren. Qed.
Lemma spec_sub P k C t A f:subst_formula f (spec P k C t A)=
 spec (subst_family f P) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. apply schema_sub. Qed.
Lemma family_shift P f:rename_family (lift_rename f) (rename_family Datatypes.S P)=rename_family Datatypes.S (rename_family f P).
Proof. unfold rename_family;rewrite !schema_comp;apply schema_ext;intro t;apply rename_shift. Qed.
Lemma family_inst P t:subst_family (replace_zero t) (rename_family Datatypes.S P)=P.
Proof. unfold subst_family,rename_family;rewrite schema_comp;rewrite <-(schema_id S P) at 2;apply schema_ext;apply instantiate_shift_term. Qed.
Lemma family_assign n P a:subst_family (assign n a) (up_family n P)=P.
Proof. unfold subst_family,up_family,rename_family;rewrite schema_comp;rewrite <-(schema_id S P) at 2;apply schema_ext;apply assign_up. Qed.
Lemma up_ren n P f:rename_family (lift_many n f) (up_family n P)=up_family n (rename_family f P).
Proof. unfold up_family,rename_family;rewrite !schema_comp;apply schema_ext;intro t;apply up_rename. Qed.
Lemma up_sub n P f:subst_family (lifts n f) (up_family n P)=up_family n (subst_family f P).
Proof. unfold up_family,rename_family,subst_family;rewrite !schema_comp;apply schema_ext;intro t;apply lifted_up. Qed.
Definition code_case F x k C t A:=Imp (Eq x (query Typing [k;C;t;A])) (spec F k C t A).
Definition at_code F x:=alls 4 (normal_bound (origin F))
 (code_case (up_family 4 F) (up 4 x)
 (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property F:=at_code (rename_family Datatypes.S F) (Var 0).
Definition candidate F Q:=ArithmeticFiniteSets.realizes
 (ArithmeticRememberedInvariant.remember (normal_table (origin F)) (property F)) Q (Succ (normal_bound (origin F))).
Lemma case_bounded F x k C t A : bounded (code_case F x k C t A).
Proof. apply bounded_imp;[constructor|apply spec_bounded]. Qed.
Lemma at_bounded F x : bounded (at_code F x).
Proof. apply alls_bounded,case_bounded. Qed.
Lemma code_case_rename F x k C t A f : rename_formula f (code_case F x k C t A)=
 code_case (rename_family f F) (rename_term f x) (rename_term f k) (rename_term f C) (rename_term f t) (rename_term f A).
Proof. unfold code_case,query;cbn [rename_formula];rewrite invoke_rename,spec_ren;reflexivity. Qed.
Lemma at_code_rename F x f : rename_formula f (at_code F x)=
 at_code (rename_family f F) (rename_term f x).
Proof. unfold at_code;rewrite all_block_rename,code_case_rename,up_ren,!up_rename,origin_ren;reflexivity. Qed.
Lemma code_case_subst F x k C t A f : subst_formula f (code_case F x k C t A)=
 code_case (subst_family f F) (subst_term f x) (subst_term f k) (subst_term f C) (subst_term f t) (subst_term f A).
Proof. unfold code_case,query;cbn [subst_formula];rewrite invoke_subst,spec_sub;reflexivity. Qed.
Lemma at_code_subst F x f : subst_formula f (at_code F x)=
 at_code (subst_family f F) (subst_term f x).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,code_case_subst,up_sub,!lifted_up,origin_sub;reflexivity. Qed.
Lemma property_inst F x : inst x (property F)=at_code F x.
Proof. unfold property,inst;rewrite at_code_subst,family_inst;reflexivity. Qed.
Lemma property_rename F f : rename_formula (lift_rename f) (property F)=
 property (rename_family f F).
Proof. unfold property;rewrite at_code_rename,family_shift;reflexivity. Qed.
Lemma candidate_rename F Q f : rename_formula f (candidate F Q)=
 candidate (rename_family f F) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,remember_rename,property_rename,origin_ren;reflexivity. Qed.
Definition equal_k G F k C t A k2 (H:derives G (Eq k k2))
 (HP:derives G (spec F k C t A)) : derives G (spec F k2 C t A).
Proof.
 pose proof (eq_subst G k k2 (spec (rename_family Datatypes.S F) (Var 0) (shift_term C) (shift_term t) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_sub,!family_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Definition equal_C G F k C t A C2 (H:derives G (Eq C C2))
 (HP:derives G (spec F k C t A)) : derives G (spec F k C2 t A).
Proof.
 pose proof (eq_subst G C C2 (spec (rename_family Datatypes.S F) (shift_term k) (Var 0) (shift_term t) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_sub,!family_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Definition equal_t G F k C t A t2 (H:derives G (Eq t t2))
 (HP:derives G (spec F k C t A)) : derives G (spec F k C t2 A).
Proof.
 pose proof (eq_subst G t t2 (spec (rename_family Datatypes.S F) (shift_term k) (shift_term C) (Var 0) (shift_term A))) as HE.
 unfold inst in HE;rewrite !spec_sub,!family_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Definition equal_A G F k C t A A2 (H:derives G (Eq A A2))
 (HP:derives G (spec F k C t A)) : derives G (spec F k C t A2).
Proof.
 pose proof (eq_subst G A A2 (spec (rename_family Datatypes.S F) (shift_term k) (shift_term C) (shift_term t) (Var 0))) as HE.
 unfold inst in HE;rewrite !spec_sub,!family_inst in HE;cbn [subst_term replace_zero] in HE;
 rewrite !instantiate_shift_term in HE;exact (HE H HP).
Defined.
Definition introduce G F k C t A (H:derives G (spec F k C t A)) :
 derives G (at_code F (query Typing [k;C;t;A])).
Proof.
 pose proof (push 4 (normal_bound (origin F)) G _ H) as HH;unfold raise in HH;rewrite spec_ren in HH.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?X::?K) _=>pose proof (here K X) as HE end.
 unfold up,query in HE;rewrite invoke_rename in HE.
 eapply equal_A;[exact (argument _ _ _ _ _ 3 HE)|].
 eapply equal_t;[exact (argument _ _ _ _ _ 2 HE)|].
 eapply equal_C;[exact (argument _ _ _ _ _ 1 HE)|].
 eapply equal_k;[exact (argument _ _ _ _ _ 0 HE)|apply under;exact HH].
Defined.
Definition other G F op xs (HO:opcode_number op<>opcode_number (slot Typing)) :
 derives G (at_code F (invoke op xs)).
Proof.
 unfold at_code,code_case,up;rewrite invoke_rename.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
 eapply different_calls;[exact HO|apply here].
Defined.
Definition extract G F Q k C t A (HR:derives G (candidate F Q))
 (HF:derives G (fact Q (Succ (normal_bound (origin F))) (slot Typing) [k;C;t;A])) : derives G (spec F k C t A).
Proof.
 pose proof (ArithmeticRememberedInvariant.conclusion G _ _ _ _ _ _ HR HF) as HP;rewrite property_inst in HP.
 pose (f:=fun i=>match i with 0=>A|1=>t|2=>C|_=>k end).
 assert (HB:forall i,i<4->derives G (Le (f i) (normal_bound (origin F)))).
 { intros [|[|[|[|i]]]] Hi;try lia;unfold f;apply reflects;
   first [exact (field_bound G _ _ (slot Typing) [k;C;t;A] 3 HF)|
    exact (field_bound G _ _ (slot Typing) [k;C;t;A] 2 HF)|exact (field_bound G _ _ (slot Typing) [k;C;t;A] 1 HF)|
    exact (field_bound G _ _ (slot Typing) [k;C;t;A] 0 HF)]. }
 pose proof (assigned 4 G (normal_bound (origin F)) _ f HB HP) as H.
 rewrite code_case_subst,family_assign,!assign_up in H;apply (imp_elim _ _ _ H),eq_reflexivity.
Defined.

Definition premise G F Q k C t A (HR:derives G (candidate F Q))
 (HF:derives G (fact Q (Succ (normal_bound (origin F))) (slot Typing) [k;C;t;A])) :
 derives G (And (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C t A) (spec F k C t A)).
Proof. apply and_intro;[eapply ArithmeticRememberedInvariant.original_fact|eapply extract];eassumption. Defined.
End Invariant.
End ArithmeticTypedFamilyInvariant.
Print Assumptions ArithmeticTypedFamilyInvariant.premise.
