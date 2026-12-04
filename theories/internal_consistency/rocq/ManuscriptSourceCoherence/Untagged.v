(** The auxiliary translation used for comparing source classifiers. All
    products have ranks (0,0) in this translation. The subject tagger used
    for execution retains the grades from the actual formation proofs. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From PTSrk.SelfConsistency Require Import ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition target k x y :=
 match k with pi => TypingProgram.prod (nc 0) (nc 0) x y | _ => form k x y end.
Definition fields k (a:env) := [form k (a 0) (a 1);
 match k with universe|index => form k (a 0) (a 1) | _ => target k (a 2) (a 3) end].
Definition children k (a:env):list query :=
 match k with universe|index => [] | _ => [(Code,[a 0;a 2]);(Code,[a 1;a 3])] end.
Definition rule k := ArithmeticRelativeHornSyntax.Rule
 (make Code (fields k Var) (map request (children k Var)) []) (length (children k Var)).
Definition program := map rule shapes.
Definition slot k := match k with universe=>0 | index=>1 | pi=>2 | lambda=>3 | app=>4 end.
Definition table V H := ArithmeticPositiveClosureSyntax.least
 (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) H (Succ V).
Definition row V H x z:=fact H (Succ V) Code [x;z].
Lemma build G V : derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V)) (table (shift_term V) (Var 0))).
Proof.
 pose proof(ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term Zero) (shift_term Zero))
   (Succ V) (operator_bounded _ _ _ _)) as D. unfold ArithmeticPositiveActions.insert in D.
 rewrite (ArithmeticRelativeHornActions.operator_rename program V Zero Zero S) in D;exact D.
Qed.
Lemma model_sub V H s : subst_formula s (table V H)=table (subst_term s V) (subst_term s H).
Proof. unfold table;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity.
Qed.
Lemma install G V H k a (M:derives G(table V H))(B:forall i,derives G(Le(a i)V))
 (C:CostProgram.facts G V H (children k a))(pay:derives G(Le(invoke Code(fields k a))V)):
 derives G(fact H(Succ V)Code(fields k a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program (rule k)(slot k) V Zero Zero H (Succ V) a);
 [destruct k;reflexivity|exact M|intros;apply B|destruct k;apply eq_reflexivity|destruct k;apply eq_reflexivity|
 |destruct k;apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone,pay].
 pose proof(CostProgram.values _ _ _ _ C) as D;destruct k;exact D.
Qed.
Print Assumptions build.
Print Assumptions install.
