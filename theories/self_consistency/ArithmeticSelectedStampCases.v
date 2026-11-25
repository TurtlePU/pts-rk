(** The local information in a selected occurrence row, obtained from its
    actual finite least certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampProgram.
Module ArithmeticSelectedStampCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedStampProgram.ArithmeticSelectedStampProgram.

Local Abbreviation fs:=(nat->term).
Definition model_at (p:fs):=model (p 0) (p 2) (p 3) (p 1).
Definition entry (p:fs):=selected (p 1) (p 0).
Definition constraints q (s:fs):=match q with VarLeaf Lt=>And (Le (Succ (s 4)) (s 1)) (Eq Zero Zero)
 |VarLeaf Gt=>And (Le (Succ (s 1)) (s 4)) (Eq Zero Zero)|_=>Eq Zero Zero end.
Definition data G q (p s:fs):Type:=match q with SortLeaf=>unit
 |VarLeaf o=>derives G (ArithmeticCheckerFacts.fact (p 2) (p 3) Natural [s 3;index_for o s])
 |_=> (derives G (entry p (s 0) (s 1) (s 3) (s 5) (s 2)) *
       derives G (entry p (child q (s 0)) (child q (s 1)) (s 4) (s 6) (s 2)))%type end.
Definition arity q:=local_count (body (clause q)).
Definition head_args q (s:fs):=[s 0;s 1;source q s;stamp q s;s 2].
Definition callback G (p:fs) n k t l a X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall q (s:fs),
 derives K (Eq (s 0) (rename_term f n))->derives K (Eq (s 1) (rename_term f k))->derives K (Eq (source q s) (rename_term f t))->
 derives K (Eq (stamp q s) (rename_term f l))->derives K (Eq (s 2) (rename_term f a))->
 derives K (constraints q s)->data K q (ren f p) s->derives K (rename_formula f X).
Definition branch_case G q p n k t l a X (go:callback G p n k t l a X):branch (clause q) G (p 0) (p 2) (p 3) (p 1) (Succ (p 0)) (query n k t l a) X.
Proof.
 unfold branch,raise;eapply (go _ (fun i=>arity q+i) (ArithmeticFusedZeroFrameWitnesses.raised (arity q) (p 0) G _) q Var).
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;k;t;l;a] 0);[destruct q as [|[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;k;t;l;a] 1);[destruct q as [|[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;k;t;l;a] 2);[destruct q as [|[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;k;t;l;a] 3);[destruct q as [|[]|[]|];reflexivity|apply here].
 - eapply (argument _ (clause q) _ _ _ _ Context (head_args q Var) [n;k;t;l;a] 4);[destruct q as [|[]|[]|];reflexivity|apply here].

 - match goal with |-derives ?J _=>pose proof (ArithmeticRelativeHornArguments.tests J (clause q) (p 2) (p 3) (p 1) (Succ (p 0)) (query n k t l a) (here _ _)) as E end;destruct q as [|[]|[]|];exact E.
 - destruct q as [|[]|[]|];[exact tt| | | |split|split|split].
   all: first [eapply (external_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n k t l a) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n k t l a) 0);[cbn;lia|reflexivity|apply here]|eapply (recursive_premise _ _ (p 2) (p 3) (p 1) (Succ (p 0)) (query n k t l a) 1);[cbn;lia|reflexivity|apply here]].
Defined.
Theorem invert G p n k t l a X (M:derives G (model_at p)) (O:derives G (entry p n k t l a)) (go:callback G p n k t l a X):derives G X.
Proof. eapply cases;[exact M|exact O|]. unfold program,kinds;cbn [map];repeat split;try exact tt.
 all: first [eapply (branch_case G SortLeaf p n k t l a X go)|eapply (branch_case G (VarLeaf Datatypes.Eq) p n k t l a X go)|eapply (branch_case G (VarLeaf Lt) p n k t l a X go)|eapply (branch_case G (VarLeaf Gt) p n k t l a X go)|eapply (branch_case G (Binder false) p n k t l a X go)|eapply (branch_case G (Binder true) p n k t l a X go)|eapply (branch_case G AppNode p n k t l a X go)]. Qed.
End ArithmeticSelectedStampCases.
Print Assumptions ArithmeticSelectedStampCases.invert.
