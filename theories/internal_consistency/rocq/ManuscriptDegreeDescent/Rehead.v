(** Reduce the operator head cap after a genuine nonfiring Children row.
    The original cap address pays for the smaller one in the same table. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Import DegreeCaps StayedLambda.
From ManuscriptArithmeticPass Require DegreeProgram PassRows.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticMaximumFunctionality
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition replace_head (y:term)(a:env) j:=match j with 0=>y|S j=>a(S j)end.
Definition subject i a:=nth 0(fields i a)Zero.
Definition marks i a:=nth 1(fields i a)Zero.
Lemma entry i a:fields i a=[subject i a;marks i a;a 0;a 1].
Proof. destruct i;reflexivity. Qed.
Lemma edited i a y:fields i(replace_head y a)=[subject i a;marks i a;y;a 1].
Proof. destruct i;reflexivity. Qed.
Lemma recover G W R qs(P:PassRows.outcome_rows G R(Succ W)qs):CostProgram.facts G W R qs.
Proof.
 induction qs as [|[o xs] qs IH];[exact tt|]. split;[exact(P 0 _ _ eq_refl)|].
 apply IH;intros j op ys E;exact(P(S j)_ _ E).
Qed.
Lemma replace G V W R D i a y (M:derives G(table V W R D))(B:forall j,j<arity i->derives G(Le(a j)V))
 (row:derives G(cap V D(subject i a)(marks i a)(a 0)(a 1)))(le:derives G(Le y(a 0)))
 (C:PassRows.outcome_rows G D(Succ V)(subtrees i a))(O:PassRows.outcome_rows G R(Succ W)(grades i a))
 (T:derives G(test i (replace_head y a))):
 derives G(cap V D(subject i a)(marks i a)y(a 1)).
Proof.
 unfold cap;rewrite <-edited;apply install_locals with(W:=W)(R:=R);[exact M| | | |exact T|].
 - intros [|j] lim;[eapply transitive;[exact le|apply B,lim]|apply B,lim].
 - destruct i;apply recover,C.
 - destruct i;apply recover,O.
 - rewrite edited;eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ row)].
   do 3 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact le|apply reflexive].
Qed.
Theorem after_stay G V D P H W R k s h u v x y p
 (caps:derives G(table V W R D))(pass:derives G(DegreeProgram.table P W R H))
 (raw:derives G(model W R(Succ W)))(head:derives G(cap V D s h(Succ k)p))
 (stayed:derives G(DegreeProgram.link P H(Succ k)s h u v x y Zero)):
 derives G(cap V D s h k p).
Proof.
 eapply (DegreeCaps.inspect_locals _ _ _ _ _ _ _ _ _ _ caps head).
 intros i J f a mv B F T C O.
 pose proof(mv _ head)as original;unfold cap in original;rewrite fact_rename in original.
 pose proof(mv _ caps)as md;unfold table in md;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in md.
 pose proof(mv _ raw)as old;rewrite model_rename in old. pose proof(mv _ pass)as pt;rewrite PassRows.table_ren in pt.
 pose proof(mv _ stayed)as row;unfold DegreeProgram.link in row;rewrite fact_rename in row.
 pose proof(F 2)as level;pose proof(F 3)as peak;rewrite entry in level,peak.
 assert(input:derives J(cap(rn f V)(rn f D)(subject i a)(marks i a)(a 0)(a 1))).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ (map(rn f)[s;h;Succ k;p]));[|exact original].
   repeat split;first [apply symmetry;exact(F 0)|apply symmetry;exact(F 1)|apply symmetry;exact level|apply symmetry;exact peak|exact tt]. }
 assert(smaller:derives J(Le(rn f k)(a 0)))by(eapply right_equality;[apply symmetry;exact level|apply ArithmeticCallBounds.forget_successor,reflexive]).
 assert(guard:derives J(test i(replace_head(rn f k)a))).
 { destruct i;try apply eq_reflexivity.
   eapply(StayedLambda.lower J _ _ _ _ _ (a 2)(a 3)(a 4)(a 5)(a 6)(rn f u)(rn f v)(rn f x)(rn f y)(a 8)(a 9)(a 10) pt old).
   - apply and_intro;[exact(O 0 _ _ eq_refl)|apply and_intro;[exact(O 1 _ _ eq_refl)|exact(O 2 _ _ eq_refl)]].
   - eapply right_equality;[exact level|exact T].
   - eapply (ArithmeticFactTransport.transport _ _ _ _ (map(rn f)(DegreeProgram.link_args(Succ k)s h u v x y Zero)));[|exact row].
     repeat split;first[apply eq_reflexivity|apply symmetry;exact(F 0)|apply symmetry;exact(F 1)|exact tt]. }
 unfold cap;rewrite fact_rename.
 eapply (ArithmeticFactTransport.transport _ _ _ _ [subject i a;marks i a;rn f k;a 1]);[|exact(replace _ _ _ _ _ _ _ _ md B input smaller C O guard)].
 repeat split;first[exact(F 0)|exact(F 1)|apply eq_reflexivity|exact peak|exact tt].
Qed.
Print Assumptions after_stay.
