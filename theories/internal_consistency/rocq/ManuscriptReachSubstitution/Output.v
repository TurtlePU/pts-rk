(** The three outputs are bounded by the raw substitution table width.
    The inner packet has a single typing and rewrite certificate and the
    four model numbers required to read it. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachSetup Require Standalone.
From ManuscriptReachPacket Require Packet.
From ManuscriptReachSubstitution Require Inputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).

Definition mid U V L := Standalone.middle(Standalone.base U V L).
Definition parameters U V L (a:env) := mid U V L :: front 13 a.
Definition matrix (e:env) := Packet.result(e 3)
 (Inputs.output(fun i=>e(4+i))(e 0)(e 1)(e 2)).
Lemma packet_ext mid a b (same:forall i,a i=b i):Packet.result mid a=Packet.result mid b.
Proof.
 unfold Packet.result,locals;f_equal;apply call_ext;intro i;unfold mapped;rewrite same;reflexivity.
Qed.
Lemma matrix_sub e f : subst_formula f(matrix e)=matrix(mapped(subst_term f)e).
Proof.
 unfold matrix;rewrite Packet.result_sub;apply packet_ext;intro i.
 do 16 (destruct i as [|i];[reflexivity|]);destruct i;reflexivity.
Qed.
Definition result U V L a := locals 3 U (matrix Var)(parameters U V L a)(fun _=>Zero).

Lemma bounded_result U V L a : bounded(result U V L a).
Proof.
 exact(locals_bounded 3 U(matrix Var)(parameters U V L a)(fun _=>Zero)
   (Packet.bounded_result(Var 3)(Inputs.output(fun i=>Var(4+i))(Var 0)(Var 1)(Var 2)))).
Qed.
Lemma result_ren U V L a f : rename_formula f(result U V L a) =
 result(rn f U)(rn f V)(rn f L)(act f a).
Proof.
 unfold result;rewrite locals_ren. unfold parameters,mid,Standalone.middle,Standalone.base,front.
 cbn [map rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename;try rewrite map_map;reflexivity.
Qed.
Lemma put G U V L a s h T
 (s_bound:derives G(Le s U))(h_bound:derives G(Le h U))(t_bound:derives G(Le T U))
 (proof:derives G(Packet.result(mid U V L)(Inputs.output a s h T))):
 derives G(result U V L a).
Proof.
 apply(introduce G 3 U (matrix Var)(parameters U V L a)(fun _=>Zero)(fields[s;h;T](fun _=>Zero))).
 - intros [|[|[|j]]] small;cbn [fields];try lia;assumption.
 - unfold call;rewrite matrix_sub.
   change(derives G(Packet.result(mid U V L)(Inputs.output a s h T)));exact proof.
Qed.

Theorem open_outputs G U V L a Z (got:derives G(result U V L a))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall s h T,
 derives J(Le s(rn f U))->derives J(Le h(rn f U))->derives J(Le T(rn f U))->
 derives J(Packet.result(mid(rn f U)(rn f V)(rn f L))(Inputs.output(act f a)s h T))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(eliminate G 3 U (matrix Var)(parameters U V L a)(fun _=>Zero)Z got);intros J f m v sizes row.
 apply(use J f m(v 0)(v 1)(v 2));try (apply sizes;lia).
 unfold call in row;rewrite matrix_sub in row.
 change(derives J(Packet.result(rn f(mid U V L))(Inputs.output(act f a)(v 0)(v 1)(v 2))))in row.
 unfold mid,Standalone.middle in row;rewrite ArithmeticTermTowerBounds.iterate_rename in row;exact row.
Qed.
Print Assumptions open_outputs.
