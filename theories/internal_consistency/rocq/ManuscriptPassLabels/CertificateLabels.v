(** Read latent lambda grades from a six-rule certificate. A conversion
    forwards its child's label tree. A lambda records the two numerical
    codes in its own introduction certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction
 ArithmeticRelativeHornActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticFiniteLeastRelation
 ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions ArithmeticPositiveActions ArithmeticLogicalDeductions ArithmeticSuccessorDeductions
 ArithmeticArgumentPruning ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallBounds ArithmeticOrderDeductions.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Import SubjectTags (source_rule,sort_case,variable_case,product_case,lambda_case,application_case,conversion_case).
Definition certificate k (a:nat->term):=match k with
 |sort_case=>node CSort[a 0] | variable_case=>node CVar[a 0]
 |product_case=>node CProduct[a 0;a 1;a 2;a 3]
 |lambda_case=>node CAbstraction[a 0;a 1;a 2;a 3;a 4;a 5]
 |application_case=>node CApplication[a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7]
 |conversion_case=>node CConversion[a 0;a 1;a 2;a 3] end.
Definition marks k (a:nat->term):=match k with
 |sort_case|product_case=>SubjectTags.zero_sort |variable_case=>var(a 0)
 |lambda_case=>lam (SubjectTags.grades(a 0)(a 1)) (a 6)
 |application_case=>ap(a 8)(a 9) |conversion_case=>a 4 end.
Definition children k (a:nat->term):list (list term):=match k with
 |lambda_case=>[[a 5;a 6]] |application_case=>[[a 6;a 8];[a 7;a 9]]
 |conversion_case=>[[a 2;a 4]]|_=>[] end.
Definition instruction k:=Rule (make Tree [certificate k Var;marks k Var] (map(invoke Tree)(children k Var))[])
 (length(children k Var)).
Definition program:=map instruction SubjectTags.all.
Definition model V H:=ArithmeticPositiveClosureSyntax.least(operator program(shift_term V)(shift_term Zero)(shift_term Zero))H(Succ V).
Definition row V H c h:=fact H(Succ V)Tree[c;h].
Definition paired V H TV TH n D E c s h T g:=And(typed TV TH n D E c s T g)(row V H c h).
Theorem build G V:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))(model(shift_term V)(Var 0))).
Proof. pose proof(ArithmeticFiniteLeastRelation.construct_least G (operator program(shift_term V)(shift_term Zero)(shift_term Zero))(Succ V)(operator_bounded _ _ _ _))as P.
 unfold ArithmeticPositiveActions.insert in P;rewrite(ArithmeticRelativeHornActions.operator_rename program V Zero Zero S)in P;exact P. Qed.
Definition arity k:=match k with sort_case|variable_case=>1|product_case=>4|lambda_case=>7|application_case=>10|conversion_case=>5 end.
Lemma width k:ArithmeticClauseFormula.local_count(body(instruction k))=arity k.
Proof. destruct k;vm_compute;reflexivity. Qed.
Definition premises V H k r:=ArithmeticClauseInvariant.formulas(map(fun xs=>fact H(Succ V) Tree xs)(children k r)).
Theorem install G V H k a (M:derives G(model V H))(B:forall i,i<arity k->derives G(Le(a i)V))
 (I:derives G(premises V H k a))(F:derives G(Le(invoke Tree[certificate k a;marks k a]) V)):
 derives G(row V H (certificate k a)(marks k a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program(instruction k)(SubjectTags.rank k)V Zero Zero H(Succ V)a);
 [destruct k;reflexivity|exact M|rewrite width;exact B| | | | |apply ArithmeticSuccessorDeductions.successor_monotone,F].
 - destruct k;apply eq_reflexivity.
 - destruct k;apply eq_reflexivity.
 - pose proof(SubjectTags.row_values _ _ _ _ I)as p;destruct k;exact p.
 - destruct k;apply eq_reflexivity.
Qed.
Lemma var_row G V H i (M:derives G(model V H))(fit:derives G(Le(invoke Tree[node CVar[i];var i])V)):
 derives G(row V H(node CVar[i])(var i)).
Proof.
 apply(install _ _ _ variable_case (fun _=>i) M);[|apply eq_reflexivity|exact fit].
 intros j _;eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
 eapply ArithmeticOrderDeductions.transitive;[exact(ArithmeticCallBounds.call_field G Tree [node CVar[i];var i] 1)|exact fit].
Qed.
Print Assumptions build.
Print Assumptions install.
