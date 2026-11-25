(** Every introduced binder records the check on its actual body stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticPositiveClosureSyntax ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticSuccessorDeductions
 ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram.
Module ArithmeticGuardedStampConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGuardedStampProgram.ArithmeticGuardedStampProgram.
Local Abbreviation fs:=(nat->term).
Definition number q:=match q with Leaf false=>0|Leaf true=>1|Binder false=>2|Binder true=>3|ApplyNode=>4 end.
Definition arity q:=local_count (body (clause q)).
Definition head_code q (s:fs):=query (s 0) (source q s) (stamp q s).
Definition data G V Z q (s:fs):Type:=match q with Leaf _=>unit|_=>(
 derives G (guarded Z V (s 0) (s 3) (s 5)) *
 derives G (guarded Z V (ArithmeticSelectedStampProgram.child (shape q) (s 0)) (s 4) (s 6)))%type end.
Definition bound_body G V T q (s:fs):Type:=match q with Binder _=>derives G (ArithmeticSelectedStampProgram.selected T V (Succ (s 0)) Zero (s 4) (s 6) (s 8))|_=>unit end.
Definition recurse G V Z q (s:fs) (D:data G V Z q s):
 derives G (values (predicate Z (Succ V)) (map (subst_term (assign (arity q) s)) (recursive (clause q)))).
Proof. destruct q as [[]|[]|];try apply eq_reflexivity.
 all: destruct D as [L R];match type of L with derives _ (guarded _ _ ?n ?x ?l)=>match type of R with derives _ (guarded _ _ ?m ?y ?r)=>
 change (derives G (And (inst (query n x l) (predicate Z (Succ V))) (And (inst (query m y r) (predicate Z (Succ V))) (Eq Zero Zero)))) end end;
 rewrite !predicate_inst;apply and_intro;[exact L|apply and_intro;[exact R|apply eq_reflexivity]]. Qed.
Definition binds G V T q (s:fs) (D:bound_body G V T q s):
 derives G (values (predicate T (Succ V)) (map (subst_term (assign (arity q) s)) (external (clause q)))).
Proof. destruct q as [[]|[]|];try apply eq_reflexivity.
 all: change (derives G (And (inst (ArithmeticSelectedStampProgram.query (Succ (s 0)) Zero (s 4) (s 6) (s 8)) (predicate T (Succ V))) (Eq Zero Zero)));
 rewrite predicate_inst;apply and_intro;[exact D|apply eq_reflexivity]. Qed.
Theorem install G V T Z q (s:fs) (M:derives G (model V T (Succ V) Z))
 (F:forall i,i<arity q->derives G (Le (s i) V)) (H:derives G (Le (head_code q s) V))
 (D:data G V Z q s) (B:bound_body G V T q s):derives G (guarded Z V (s 0) (source q s) (stamp q s)).
Proof. eapply (ArithmeticRelativeHornConstruction.instance G program (clause q) (number q) V T (Succ V) Z (Succ V) s (head_code q s));
 [destruct q as [[]|[]|];reflexivity|exact M|exact F|destruct q as [[]|[]|];apply eq_reflexivity|
 destruct q as [[]|[]|];apply eq_reflexivity|apply recurse;exact D|apply binds;exact B|apply ArithmeticSuccessorDeductions.successor_monotone;exact H]. Qed.
End ArithmeticGuardedStampConstructors.
Print Assumptions ArithmeticGuardedStampConstructors.install.
