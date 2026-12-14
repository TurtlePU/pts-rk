(** Fixed original, shift, and destination tables for the entire
    substitution. The shift service is also the source of the new Code guard. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedView SubstituteView.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticModelCarrier ArithmeticHornModelSubstitution ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition models e:=And(model(e 1)(e 2)(Succ(e 1)))(And(Untagged.table(width(e 1))(e 3))
 (And(model(e 4)(e 5)(Succ(e 4)))(And(model(e 6)(e 7)(Succ(e 6)))(And(Le(Workspace.price(width(e 1)))(e 4))
 (And(Le(e 4)(e 6))(And(Le(ArithmeticSerializationBounds.limit(e 4))(e 6))(Le(width(e 1))(e 0)))))))).
Definition tag e:=Untagged.row(width(e 1))(e 3).
Definition code e v:=fact(e 7)(Succ(e 6)) Code[v].
Definition old e:=SubstituteView.graph(e 1)(e 2).
Definition output e:=SubstituteView.graph(e 6)(e 7).
Definition input e k u x y v t z:=And(old e k u x y)(And(tag e u v)(And(tag e x t)(And(tag e y z)(code e v)))).
Lemma models_sub e s:subst_formula s(models e)=models(fun i=>st s(e i)).
Proof. unfold models,Workspace.price;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,
 Untagged.model_sub,ArithmeticTermTowerBounds.iterate_subst,ArithmeticSerializationBounds.limit_subst,!width_sub;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,models_sub;unfold models,act;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma width_ren W f:rn f(width W)=width(rn f W).
Proof. rewrite <-(ArithmeticSubstitutionComposition.term_variables (width W) f),width_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma tag_ren e x v f:rename_formula f(tag e x v)=tag(act f e)(rn f x)(rn f v).
Proof. unfold tag;rewrite row_ren,width_ren;reflexivity. Qed.
Lemma code_ren e v f:rename_formula f(code e v)=code(act f e)(rn f v).
Proof. unfold code;rewrite fact_rename;reflexivity. Qed.
Lemma output_ren e k u x y f:rename_formula f(output e k u x y)=output(act f e)(rn f k)(rn f u)(rn f x)(rn f y).
Proof. apply graph_ren. Qed.
Lemma input_ren e k u x y v t z f:rename_formula f(input e k u x y v t z)=
 input(act f e)(rn f k)(rn f u)(rn f x)(rn f y)(rn f v)(rn f t)(rn f z).
Proof. unfold input,old;cbn [rename_formula];rewrite graph_ren,!tag_ren,code_ren;reflexivity. Qed.
Ltac get_field F:=first[exact F|exact(and_left _ _ _ F)|let r:=constr:(and_right _ _ _ F)in get_field r].
Lemma room G e (F:derives G(models e)):derives G(Le(Workspace.price(width(e 1)))(e 6)).
Proof. eapply transitive with(t:=e 4);get_field F. Qed.
Lemma fits G e v (D:derives G(Le v(e 1))):derives G(Le v(width(e 1))).
Proof. eapply transitive;[exact D|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma copy G e op xs (F:derives G(models e))(D:derives G(fact(e 2)(Succ(e 1))op xs)):derives G(fact(e 7)(Succ(e 6))op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[| get_field F|get_field F|exact D].
 eapply transitive;[apply(fits _ e),reflexive|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|apply room,F]]. Qed.
