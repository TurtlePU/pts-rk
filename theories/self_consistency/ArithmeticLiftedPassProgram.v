(** The lifted pass changes a raw term and its specified decoration in one
    relation. A proxy for the independent copy table allows the beta rule
    to consult both the original raw substitution and the actual stamp copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors ArithmeticHornProofs ArithmeticBoundedClauseSyntax ArithmeticWorkerBodyParallelProgram ArithmeticNormalConstructors ArithmeticStampCopyProgram ArithmeticRankedRedexProgram.
Module ArithmeticLiftedPassProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs.
Local Abbreviation fs:=(nat->term).
Local Abbreviation cq:=ArithmeticStampCopyProgram.query.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation rigid_shape:=ArithmeticWorkerBodyParallelProgram.rigid_shape.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bt:=ArithmeticWorkerBodyParallelProgram.binder_tag.
Definition query n t l u a:=invoke Shift [n;t;l;u;a].
Definition fact Z V n t l u a:=ArithmeticCheckerFacts.fact Z (Succ V) Shift [n;t;l;u;a].
Inductive kind:=Leaf (var:bool)|Binder (lam:bool)|Keep (hd:rigid_shape)|Beta.
Definition source k (s:fs):=match k with Leaf v=>unary (ArithmeticNormalConstructors.leaf_tag v) (s 1)|Binder v=>binary (bt v) (s 1) (s 2)|_=>binary TApp (s 1) (s 2) end.
Definition old k (s:fs):=match k with Leaf _=>s 3|Binder _=>bind (s 5) (s 6) (s 3) (s 4)|_=>app (s 5) (s 3) (s 4) end.
Definition dest k (s:fs):=match k with Leaf _=>source k s|Binder v=>binary (bt v) (s 7) (s 8)|Keep h=>binary TApp (rigid h (s 7) (s 11)) (s 8)|Beta=>s 12 end.
Definition label k (s:fs):=match k with Leaf _=>s 3|Binder _=>bind (s 5) (s 6) (s 9) (s 10)|Keep _=>app (s 5) (s 9) (s 10)|Beta=>s 13 end.
Definition function k (s:fs):=match k with Keep h=>rigid h (s 7) (s 11)|Beta=>binary TLam (s 7) (s 11)|_=>s 7 end.
Definition function_label k (s:fs):=match k with Beta=>bind (s 14) (s 15) (s 16) (s 17)|_=>s 9 end.
Definition depth k (s:fs):=match k with Binder _=>Succ(s 0)|_=>s 0 end.
Definition lhs k (s:fs):=query (s 0) (s 1) (s 3) (function k s) (function_label k s).
Definition rhs k (s:fs):=query (depth k s) (s 2) (s 4) (s 8) (s 10).
Definition copied (s:fs):=cq (s 10) Zero (s 11) (s 17) (s 13).
Definition operation (s:fs):=invoke Substitute [Zero;s 8;s 11;s 12].
Definition head k (s:fs):=query (s 0) (source k s) (old k s) (dest k s) (label k s).
Definition clause k:=Rule {|ArithmeticHornProofs.head:=head k Var;premises:=match k with Leaf _=>[]|Beta=>[lhs k Var;rhs k Var;copied Var;operation Var]|_=>[lhs k Var;rhs k Var] end;guards:=[]|} (match k with Leaf _=>0|Beta=>3|_=>2 end).
Definition kinds:=[Leaf false;Leaf true;Binder false;Binder true;Keep ArithmeticWorkerBodyParallelProgram.SortHead;Keep ArithmeticWorkerBodyParallelProgram.VariableHead;Keep ArithmeticWorkerBodyParallelProgram.ProductHead;Keep ArithmeticWorkerBodyParallelProgram.ApplicationHead;Beta].
Definition number k:=match k with Leaf false=>0|Leaf true=>1|Binder false=>2|Binder true=>3|Keep h=>match h with ArithmeticWorkerBodyParallelProgram.SortHead=>4|ArithmeticWorkerBodyParallelProgram.VariableHead=>5|ArithmeticWorkerBodyParallelProgram.ProductHead=>6|ArithmeticWorkerBodyParallelProgram.ApplicationHead=>7 end|Beta=>8 end.
Definition proxy:=let c:=cq (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) in Rule {|ArithmeticHornProofs.head:=c;premises:=[c];guards:=[]|} 0.
Definition program:=map clause kinds.
Definition relation V R m C a:=Either (operator [proxy] (shift_term V) (shift_term C) (shift_term a)) (operator program (shift_term V) (shift_term R) (shift_term m)).
Definition model V R m C a Z:=least (relation V R m C a) Z (Succ V).
Lemma relation_ren V R m C a f:rename (lift_rename f) (relation V R m C a)=relation (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f C) (rename_term f a).
Proof. unfold relation;cbn [rename];rewrite !operator_rename;reflexivity. Qed.
Lemma relation_sub V R m C a f:ArithmeticPositiveSyntax.substitute (lift_subst f) (relation V R m C a)=relation (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f C) (subst_term f a).
Proof. unfold relation;cbn [ArithmeticPositiveSyntax.substitute];rewrite !relative_operator_subst;reflexivity. Qed.
Lemma model_ren V R m C a Z f:rename_formula f (model V R m C a Z)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f C) (rename_term f a) (rename_term f Z).
Proof. unfold model;rewrite least_rename,relation_ren;reflexivity. Qed.
Lemma model_sub V R m C a Z f:subst_formula f (model V R m C a Z)=model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f C) (subst_term f a) (subst_term f Z).
Proof. unfold model;rewrite least_subst,relation_sub;reflexivity. Qed.
Lemma fact_ren Z V n t l u a f:rename_formula f (fact Z V n t l u a)=fact (rename_term f Z) (rename_term f V) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f u) (rename_term f a).
Proof. unfold fact;rewrite fact_rename;reflexivity. Qed.
Lemma fact_sub Z V n t l u a f:subst_formula f (fact Z V n t l u a)=fact (subst_term f Z) (subst_term f V) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f u) (subst_term f a).
Proof. unfold fact;rewrite fact_subst;reflexivity. Qed.
Theorem exists_model G V R m C a:derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (shift_term C) (shift_term a) (Var 0))).
Proof. eapply eq_rect_r;[apply (construct_least G (relation V R m C a) (Succ V));unfold relation;constructor;apply operator_bounded|]. unfold ArithmeticPositiveActions.insert;rewrite relation_ren;reflexivity. Defined.
Definition arity k:=local_count (body (clause k)).
Definition inside G V R m C a Z op xs (M:derives G (model V R m C a Z)) (B:derives G (Le (invoke op xs) V))
 (P:derives G (Or (program_at [proxy] V C a Z (Succ V) (invoke op xs)) (program_at program V R m Z (Succ V) (invoke op xs)))):derives G (ArithmeticCheckerFacts.fact Z (Succ V) op xs).
Proof. apply and_intro;[apply successor_monotone;exact B|];eapply imp_elim;[eapply use_closed;[exact (least_closed _ _ _ _ M)|apply successor_monotone;exact B]|]. unfold relation,program_at in *;rewrite !ArithmeticHornClosureLaws.instance_formula in P;exact P. Defined.
End ArithmeticLiftedPassProgram.
Print Assumptions ArithmeticLiftedPassProgram.exists_model.
