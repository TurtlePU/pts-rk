(** Keep the actual weakening witness and the table certifying its height.
    Only the allowance in the measured packet changes from cap to parent. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticFiniteSetActions ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
From ManuscriptStandaloneWeak Require Receipt.
From ManuscriptFormationOperator Require Packet Reserve Staged.
From ManuscriptFormationGraph Require MeasuredRow CutCodomain.
From ManuscriptFormationHeight Require Depth.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation bill V:=(ArithmeticFiniteSetActions.capacity(Succ V)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Lemma same_key G Q S V H d D Y g p h parent (raw:derives G(model Q S(Succ Q)))(dim:derives G(Depth.model V H))
 (qv:le G Q V)(sf:le G S(bill V))(hf:le G H(bill V))(tr:derives G(fact S(Succ Q)Tree[p;tj d D Y(U g)]))
 (dep:derives G(Depth.tree V H p h))(paid:le G h parent):derives G(Packet.typed(bill V)d D Y parent).
Proof.
 pose(fee:=Staged.store_floor G V).
 pose(qb:=transitive _ _ _ _ qv fee).
 pose(gb:=CutCodomain.payload _ _ _(snd(CutCodomain.label_fields _ _ _ _ _ _ _ _ tr))).
 eapply(Packet.put _ _ _ _ _ _ (fun i=>nth i[Q;S;V;H;g]Zero)).
 - intros [|[|[|[|[|i]]]]] ok;try lia;first[exact qb|exact sf|exact fee|exact hf|exact(transitive _ _ _ _ gb qb)].
 - exact(and_intro _ _ _ raw(and_intro _ _ _ dim(MeasuredRow.put _ _ _ _ _ _ _ p h tr dep paid))).
Qed.

Theorem publish G Q V d D Y g cap parent z (qv:le G Q V)(paid:le G cap parent)
 (room:le G(ArithmeticScopeCarrier.scope_limit(bill V))z)
 (receipt:derives G(Receipt.result Q V(tj d D Y(U g))cap)):derives G(Reserve.typed z d D Y parent).
Proof.
 apply(Reserve.put G z d D Y parent(bill V)room).
 eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ receipt);intros J f m v bounds rows.
 cbn [map]in rows;rewrite Receipt.literal in rows;rewrite Packet.moved.
 pose(raw:=and_left _ _ _ rows);pose(dim:=and_left _ _ _(and_right _ _ _ rows)).
 pose(p:=and_right _ _ _(and_right _ _ _ rows)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ p);intros K u key height act tr dep limit;rewrite Packet.moved.
 pose proof(act _ raw)as src;rewrite model_rename in src.
 pose proof(act _ dim)as dst;rewrite Depth.model_ren in dst.
 change(derives K(fact(rn u(v 0))(Succ(rn u(rn f Q)))Tree[key;tj(rn u(rn f d))(rn u(rn f D))(rn u(rn f Y))(U(rn u(rn f g)))]))in tr.
 exact(same_key _ _ _ _ _ _ _ _ _ _ _ _ src dst(act _ (m _ qv))(act _ (bounds 0 ltac:(lia)))(act _ (bounds 1 ltac:(lia)))tr dep
  (transitive _ _ _ _ limit(act _ (m _ paid)))).
Qed.
Print Assumptions publish.
