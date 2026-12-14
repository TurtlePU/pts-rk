(** A hereditary bound on individual numerical labels. The term and stamp
    are paired at every child; only the root and binder grades pay the bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticFiniteSetActions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticHornInstanceSyntax ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticFusedZeroFrameWitnesses ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuccessorDeductions.
Module ArithmeticRankedLabelCeiling.
Import ListNotations ArithmeticHornProofs ArithmeticFiniteSetActions.ArithmeticFiniteSetActions StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation kind:=ArithmeticRankedRedexProgram.kind.
Local Abbreviation leaf:=ArithmeticRankedRedexProgram.Leaf.
Local Abbreviation binder:=ArithmeticRankedRedexProgram.Binder.
Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation source:=ArithmeticRankedRedexCases.source.
Local Abbreviation stamp:=ArithmeticRankedRedexCases.stamp.
Local Abbreviation grade:=ArithmeticRankedRedexCases.grade.
Definition domain k (s:fs):=match k with binder _=>s 10|_=>Zero end.
Definition query B t l:=invoke Context [B;t;l].
Definition actual Z V B t l:=ArithmeticCheckerFacts.fact Z (Succ V) Context [B;t;l].
Definition clause k:=let h:=query (Var 0) (source k Var) (stamp k Var) in
 let tests:=[LessEq (grade k Var) (Var 0);LessEq (domain k Var) (Var 0)] in
 match k with leaf _=>Rule {|head:=h;premises:=[];guards:=tests|} 0
 |_=>Rule {|head:=h;premises:=[query (Var 0) (Var 2) (Var 4);query (Var 0) (Var 3) (Var 5)];guards:=tests|} 2 end.
Definition kinds:=[leaf false;leaf true;binder false;binder true;app false].
Definition program:=map clause kinds.
Definition model V Z:=least (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) Z (Succ V).
Lemma model_rename V Z f:rename_formula f (model V Z)=model (rename_term f V) (rename_term f Z).
Proof. unfold model;rewrite least_rename;exact (f_equal (fun F=>least F (rename_term f Z) (Succ(rename_term f V))) (operator_rename program V Zero Zero f)). Qed.
Lemma actual_rename Z V B t l f:rename_formula f (actual Z V B t l)=actual (rename_term f Z) (rename_term f V) (rename_term f B) (rename_term f t) (rename_term f l).
Proof. apply ArithmeticCheckerFacts.fact_rename. Qed.
Lemma actual_subst Z V B t l f:subst_formula f (actual Z V B t l)=actual (subst_term f Z) (subst_term f V) (subst_term f B) (subst_term f t) (subst_term f l).
Proof. apply ArithmeticCheckerFacts.fact_subst. Qed.
Theorem exists_model G V:derives G (BEx (capacity (Succ V)) (model (shift_term V) (Var 0))).
Proof. pose proof (construct_least G (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) (Succ V) (operator_bounded _ _ _ _)) as H;unfold ArithmeticPositiveActions.insert in H;rewrite (operator_rename program V Zero Zero Datatypes.S) in H;exact H. Qed.
Definition constraints k (s:fs):=And (Le (grade k s) (s 0)) (And (Le (domain k s) (s 0)) (Eq Zero Zero)).
Definition data G V Z k (s:fs):Type:=match k with leaf _=>unit|_=>(derives G (actual Z V (s 0) (s 2) (s 4))*derives G (actual Z V (s 0) (s 3) (s 5)))%type end.
Definition arity k:=local_count (body (clause k)).
Definition number k:=match k with leaf false=>0|leaf true=>1|binder false=>2|binder true=>3|app _=>4 end.
Definition head_code k (s:fs):=query (s 0) (source k s) (stamp k s).
Definition recurse G V Z k (s:fs) (D:data G V Z k s):
 derives G (values (predicate Z (Succ V)) (map (subst_term (assign (arity k) s)) (recursive (clause k)))).
Proof. destruct k as [[]|[]|[]];try apply eq_reflexivity.
 all:destruct D as [L R];change (derives G (And (inst (query (s 0) (s 2) (s 4)) (predicate Z (Succ V))) (And (inst (query (s 0) (s 3) (s 5)) (predicate Z (Succ V))) (Eq Zero Zero))));rewrite !predicate_inst;apply and_intro;[exact L|apply and_intro;[exact R|apply eq_reflexivity]]. Qed.
Theorem install G V Z k (s:fs) (M:derives G (model V Z))
 (F:forall i,i<arity k->derives G (Le (s i) V)) (H:derives G (Le (head_code k s) V))
 (T:derives G (constraints k s)) (D:data G V Z k s):derives G (actual Z V (s 0) (source k s) (stamp k s)).
Proof. eapply (ArithmeticRelativeHornConstruction.instance G program (clause k) (number k) V Zero Zero Z (Succ V) s (head_code k s));
 [destruct k as [[]|[]|[]];reflexivity|exact M|exact F|destruct k as [[]|[]|[]];apply eq_reflexivity|
 destruct k as [[]|[]|[]];exact T|apply recurse;exact D|destruct k as [[]|[]|[]];apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone;exact H]. Qed.
Definition callback G V Z B t l X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k (s:fs),
 derives K (Eq (s 0) (rename_term f B))->derives K (Eq (source k s) (rename_term f t))->derives K (Eq (stamp k s) (rename_term f l))->
 derives K (constraints k s)->data K (rename_term f V) (rename_term f Z) k s->derives K (rename_formula f X).
Definition branch_case G V Z B t l X k (go:callback G V Z B t l X):
 branch (clause k) G V Zero Zero Z (Succ V) (query B t l) X.
Proof. unfold branch,raise;eapply (go _ (fun i=>arity k+i) (ArithmeticFusedZeroFrameWitnesses.raised (arity k) V G _) k Var).
 1-3: first [eapply (argument _ (clause k) _ _ _ _ Context [Var 0;source k Var;stamp k Var] [B;t;l] 0);[destruct k as [[]|[]|[]];reflexivity|apply here]|eapply (argument _ (clause k) _ _ _ _ Context [Var 0;source k Var;stamp k Var] [B;t;l] 1);[destruct k as [[]|[]|[]];reflexivity|apply here]|eapply (argument _ (clause k) _ _ _ _ Context [Var 0;source k Var;stamp k Var] [B;t;l] 2);[destruct k as [[]|[]|[]];reflexivity|apply here]].
 - match goal with |-derives ?J _=>pose proof (ArithmeticRelativeHornArguments.tests J (clause k) Zero Zero Z (Succ V) (query B t l) (here _ _)) as E end;destruct k as [[]|[]|[]];exact E.
 - destruct k as [[]|[]|[]];[exact tt|exact tt|split|split|split|split].
   all:first [eapply (recursive_premise _ _ Zero Zero Z (Succ V) (query B t l) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ Zero Zero Z (Succ V) (query B t l) 1);[cbn;lia|reflexivity|apply here]].
Defined.
Theorem invert G V Z B t l X (M:derives G (model V Z)) (O:derives G (actual Z V B t l)) (go:callback G V Z B t l X):derives G X.
Proof. eapply ArithmeticRelativeHornCases.run;[|eapply member_instance;[exact M|eapply and_left;exact O|eapply and_right;exact O]].
 unfold program,kinds;cbn [map];repeat split;try exact tt.
 all:first [apply (branch_case G V Z B t l X (leaf false) go)|apply (branch_case G V Z B t l X (leaf true) go)|apply (branch_case G V Z B t l X (binder false) go)|apply (branch_case G V Z B t l X (binder true) go)|apply (branch_case G V Z B t l X (app false) go)]. Qed.
End ArithmeticRankedLabelCeiling.
Print Assumptions ArithmeticRankedLabelCeiling.install.
Print Assumptions ArithmeticRankedLabelCeiling.invert.
