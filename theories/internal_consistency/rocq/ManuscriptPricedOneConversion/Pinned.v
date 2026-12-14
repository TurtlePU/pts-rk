(** The ten generation witnesses with two additional physical identities. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPricedGeneration Require Result.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition template:=And Result.template(And(Eq(Var 0)(Var 33))(Eq(Var 3)(Var 34))).
Definition args e a U H K h g B k:=Result.args e a U H K h g++[B;k].
Definition packet e a U H K h g B k:=locals 10 U template(args e a U H K h g B k)(fun _=>Zero).
Definition rows e a U H K h g v:=Result.rows(fields(Result.args e a U H K h g)(fun _=>Zero))v.
Lemma packet_ren e a U H K h g B k f:rename_formula f(packet e a U H K h g B k)=
 packet(mapped(rn f)e)(mapped(rn f)a)(rn f U)(rn f H)(rn f K)(rn f h)(rn f g)(rn f B)(rn f k).
Proof. unfold packet;rewrite locals_ren;reflexivity. Qed.
Lemma instance_at e a U H K h g B k v:
 call template(front 10 v++args e a U H K h g B k)(fun _=>Zero)=
 And(rows e a U H K h g v)(And(Eq(v 0)B)(Eq(v 3)k)).
Proof. change(And(call Result.template(front 10 v++args e a U H K h g B k)(fun _=>Zero))
 (And(Eq(v 0)B)(Eq(v 3)k))=And(rows e a U H K h g v)(And(Eq(v 0)B)(Eq(v 3)k))).
 rewrite Result.exact_fields;reflexivity. Qed.
Lemma put G e a U H K h g B k v
 (fit:forall i,i<10->derives G(Le(v i)U))(data:derives G(rows e a U H K h g v))
 (family:derives G(Eq(v 0)B))(key:derives G(Eq(v 3)k)):
 derives G(packet e a U H K h g B k).
Proof. apply(introduce G 10 U template _ _ v fit);rewrite instance_at;exact(and_intro _ _ _ data(and_intro _ _ _ family key)). Qed.
Theorem read G e a U H K h g B k Z (known:derives G(packet e a U H K h g B k))
 (use:forall J f,moves G J f->forall v,derives J(rows(mapped(rn f)e)(mapped(rn f)a)(rn f U)(rn f H)(rn f K)(rn f h)(rn f g)v)->
 derives J(Eq(v 3)(rn f k))->derives J(Eq(v 0)(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ _ _ _ _ _ _ known);intros J f m v fits data.
 change(derives J(call template(front 10 v++args(mapped(rn f)e)(mapped(rn f)a)(rn f U)(rn f H)(rn f K)(rn f h)(rn f g)(rn f B)(rn f k))(fun _=>Zero)))in data.
 rewrite instance_at in data.
 exact(use J f m v(and_left _ _ _ data)(and_right _ _ _(and_right _ _ _ data))(and_left _ _ _(and_right _ _ _ data))).
Qed.
Print Assumptions read.
