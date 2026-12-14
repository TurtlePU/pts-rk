(** Bounded receipt for the two chosen Shift outputs and their measured
    typing.  The shift checker is retained alongside the fresh replay tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds.
From SourceInduction Require OriginalPackets.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptStandaloneWeak Require Receipt.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Definition data B s T d D Q V h S x A:=And(model B S(Succ B))
 (And(row B S Shift[Zero;s;x])(And(row B S Shift[Zero;T;A])(Receipt.result Q V(tj d D x A)h))).
Definition template:=data(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 10)(Var 0)(Var 1)(Var 2).
Definition limit B:=Add B(OriginalPackets.capacity B).
Definition packet B s T d D Q V h:=RoundLogic.locals 3(limit B)template[B;s;T;d;D;Q;V;h](fun _=>Zero).
Lemma receipt_sub Q V j h f:subst_formula f(Receipt.result Q V j h)=Receipt.result(subst_term f Q)(subst_term f V)(subst_term f j)(subst_term f h).
Proof. unfold Receipt.result;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma literal B s T d D Q V h w:RoundLogic.call template(RoundLogic.front 3 w++[B;s;T;d;D;Q;V;h])(fun _=>Zero)=data B s T d D Q V h(w 0)(w 1)(w 2).
Proof. unfold RoundLogic.call,template,data;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,!fact_subst,receipt_sub;reflexivity. Qed.
Lemma moved B s T d D Q V h f:rename_formula f(packet B s T d D Q V h)=packet(rn f B)(rn f s)(rn f T)(rn f d)(rn f D)(rn f Q)(rn f V)(rn f h).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Theorem put G B s T d D Q V h S x A (raw:derives G(model B S(Succ B)))(bound:derives G(Le S(OriginalPackets.capacity B)))
 (left:derives G(row B S Shift[Zero;s;x]))(right:derives G(row B S Shift[Zero;T;A]))
 (typed:derives G(Receipt.result Q V(tj d D x A)h)):derives G(packet B s T d D Q V h).
Proof.
 eapply(RoundLogic.introduce G 3 _ template _ _ (fun i=>match i with 0=>S|1=>x|_=>A end)).
 - intros [|[|[|i]]] ok;try lia.
   + exact(transitive _ _ _ _ bound(ArithmeticDigitBounds.extend_left _ _ _)).
   + exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 left))(ArithmeticAdditionCancellation.extend_right _ _ _)).
   + exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 2 right))(ArithmeticAdditionCancellation.extend_right _ _ _)).
 - rewrite literal;exact(and_intro _ _ _ raw(and_intro _ _ _ left(and_intro _ _ _ right typed))).
Qed.
Theorem read G B s T d D Q V h Z (answer:derives G(packet B s T d D Q V h))
 (use:forall J f,mv G J f->forall S x A,derives J(data(rn f B)(rn f s)(rn f T)(rn f d)(rn f D)(rn f Q)(rn f V)(rn f h)S x A)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 3 _ _ _ _ _ answer);intros J f m w fits rows;cbn [map]in rows;rewrite literal in rows;exact(use _ _ m _ _ _ rows). Qed.
Print Assumptions read.
