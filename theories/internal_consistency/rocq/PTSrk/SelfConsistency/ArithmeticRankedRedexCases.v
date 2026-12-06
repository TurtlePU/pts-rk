(** Literal rule inversion for graded term occurrences. A recursive premise
    carries exactly the stamp and grade at that occurrence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.
Module ArithmeticRankedRedexCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Definition node k:=match k with Binder false=>PiNode|Binder true=>LamNode|_=>AppNode end.
Definition source k (s:fs):=match k with Leaf v=>unary (ArithmeticNormalConstructors.leaf_tag v) (s 2)|_=>binary (tag (node k)) (s 2) (s 3) end.
Definition grade k (s:fs):=match k with Leaf v=>stamp_leaf v (s 3)|Binder true=>s 11|Binder false=>Zero|Application _=>s 10 end.
Definition stamp k (s:fs):=match k with Leaf _=>grade k s|Binder _=>binder_stamp (grade k s) (s 10) (s 4) (s 5)|Application _=>app_stamp (grade k s) (s 4) (s 5) end.
Definition flag k:=match k with Binder true=>one|_=>Zero end.
Definition first_flag k (s:fs):=match k with Application true=>one|Application false=>Zero|_=>s 8 end.
Definition second_flag k (s:fs):=match k with Application _=>s 8|_=>s 9 end.
Definition constraints k (s:fs):=match k with
 |Binder true=>And (Le (Succ (s 10)) (s 11)) (And (Le (s 7) (s 11)) (Eq Zero Zero))
 |Application b=>And (Le (Succ (s 7)) (s 6)) (And (Le (s 10) (s 6)) (if b then And (Le (s 6) (s 0)) (Eq Zero Zero) else Eq Zero Zero))
 |_=>Eq Zero Zero end.
Definition entry (p:fs):=fact (p 1) (p 0).
Definition model_at (p:fs):=model (p 0) (p 2) (p 3) (p 1).
Definition left G k p (s:fs):=derives G (entry p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag k s)).
Definition right G k p (s:fs):=derives G (entry p (s 0) (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s)).
Definition data G k (p s:fs):Type:=match k with Leaf _=>derives G (ArithmeticCheckerFacts.fact (p 2) (p 3) Scope [s 1;source k s])|_=> (left G k p s*right G k p s)%type end.
Definition arity k:=local_count (body (clause k)).
Definition callback G (p:fs) d n t l g h X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k (s:fs),
 (forall i,i<arity k->derives K (Le (s i) (rename_term f (p 0))))->
 derives K (Eq (s 0) (rename_term f d))->derives K (Eq (s 1) (rename_term f n))->derives K (Eq (source k s) (rename_term f t))->
 derives K (Eq (stamp k s) (rename_term f l))->derives K (Eq (grade k s) (rename_term f g))->derives K (Eq (flag k) (rename_term f h))->
 derives K (constraints k s)->data K k (ren f p) s->derives K (rename_formula f X).
Definition branch_case G k p d n t l g h X (go:callback G p d n t l g h X):branch (clause k) G (p 0) (p 2) (p 3) (p 1) (Succ (p 0)) (query d n t l g h) X.
Proof.
 unfold branch,raise;eapply (go _ (fun i=>arity k+i) (ArithmeticFusedZeroFrameWitnesses.raised (arity k) (p 0) G _) k Var).
 - intros i v;apply under;exact (ArithmeticClauseAssignments.variable_bound (arity k) (p 0) G i v).
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 0);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 1);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 2);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 3);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 4);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - eapply (argument _ (clause k) _ _ _ _ Context [Var 0;Var 1;source k Var;stamp k Var;grade k Var;flag k] [d;n;t;l;g;h] 5);[destruct k as [[]|[]|[]];reflexivity|apply here].
 - match goal with |-derives ?J _=>pose proof (ArithmeticRelativeHornArguments.tests J (clause k) (p 2) (p 3) (p 1) (Succ (p 0)) (query d n t l g h) (here _ _)) as E end;destruct k as [[]|[]|[]];exact E.
 - destruct k as [[]|[]|[]];[| |split|split|split|split].
   all: first [eapply (external_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query d n t l g h) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query d n t l g h) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query d n t l g h) 1);[cbn;lia|reflexivity|apply here]].
Defined.
Theorem invert G p d n t l g h X (M:derives G (model_at p)) (O:derives G (entry p d n t l g h)) (go:callback G p d n t l g h X):derives G X.
Proof. eapply cases;[exact M|exact O|]. unfold program,kinds;cbn [map];repeat split;try exact tt.
 all: first [eapply (branch_case G (Leaf false) p d n t l g h X go)|eapply (branch_case G (Leaf true) p d n t l g h X go)|eapply (branch_case G (Binder false) p d n t l g h X go)|eapply (branch_case G (Binder true) p d n t l g h X go)|eapply (branch_case G (Application false) p d n t l g h X go)|eapply (branch_case G (Application true) p d n t l g h X go)]. Qed.
End ArithmeticRankedRedexCases.
Print Assumptions ArithmeticRankedRedexCases.invert.
