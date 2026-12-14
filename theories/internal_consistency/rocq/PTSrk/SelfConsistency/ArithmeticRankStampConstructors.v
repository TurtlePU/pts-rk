(** Introduction for the same six literal graded-syntax clauses used by
    rank-zero rigidity and selection. The finite model is constructed in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticSuccessorDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax ArithmeticHornInstanceSyntax.
Module ArithmeticRankStampConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Definition number k:=match k with Leaf false=>0|Leaf true=>1|Binder false=>2|Binder true=>3|Application false=>4|Application true=>5 end.
Definition head_code k (s:nat->term):=query (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k).
Definition recursive_facts G k p (s:nat->term) (D:data G k p s):
 derives G (values (predicate (p 1) (Succ (p 0))) (map (subst_term (assign (arity k) s)) (recursive (clause k)))).
Proof.
 destruct k as [v|v|v];destruct v;try apply eq_reflexivity.
 all: destruct D as [L R];unfold left, right,entry in L,R;
 match type of L with derives _ (fact _ _ ?d ?n ?t ?l ?g ?h)=>match type of R with derives _ (fact _ _ ?a ?b ?c ?u ?v ?w)=>
 change (derives G (And (inst (query d n t l g h) (predicate (p 1) (Succ (p 0)))) (And (inst (query a b c u v w) (predicate (p 1) (Succ (p 0)))) (Eq Zero Zero)))) end end;
 rewrite !predicate_inst;apply and_intro;[exact L|apply and_intro;[exact R|apply eq_reflexivity]].
Qed.
Definition external_facts G k p (s:nat->term) (D:data G k p s):
 derives G (values (predicate (p 2) (p 3)) (map (subst_term (assign (arity k) s)) (external (clause k)))).
Proof.
 destruct k as [v|v|v];destruct v;try apply eq_reflexivity.
 all: unfold data in D;match type of D with derives _ (ArithmeticCheckerFacts.fact _ _ ?op ?xs)=>change (derives G (And (inst (invoke op xs) (predicate (p 2) (p 3))) (Eq Zero Zero))) end;rewrite predicate_inst;apply and_intro;[exact D|apply eq_reflexivity].
Qed.
Theorem install G k p (s:nat->term) (M:derives G (model_at p))
 (F:forall i,i<arity k->derives G (Le (s i) (p 0))) (H:derives G (Le (head_code k s) (p 0)))
 (T:derives G (constraints k s)) (D:data G k p s):
 derives G (entry p (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (clause k) (number k) (p 0) (p 2) (p 3) (p 1) (Succ(p 0)) s (head_code k s));
 [destruct k as [[]|[]|[]];reflexivity|exact M|exact F|destruct k as [[]|[]|[]];apply eq_reflexivity|
 destruct k as [[]|[]|[]];exact T|apply recursive_facts;exact D|apply external_facts;exact D|apply ArithmeticSuccessorDeductions.successor_monotone;exact H].
Qed.
End ArithmeticRankStampConstructors.
Print Assumptions ArithmeticRankStampConstructors.install.
