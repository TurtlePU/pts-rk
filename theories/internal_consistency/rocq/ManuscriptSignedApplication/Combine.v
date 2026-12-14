(** Combine independently paid equality children. The receiver pays a sum of
    three bounds using the two tower steps available at each addition. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedApplication Require Credit History Join.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticDecoration Require TagPackets RuleStorage Storage.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation t:=Query.trace.
Lemma rows_ren V H z n A B x y ep f:rename_formula f(Credit.rows V H z n A B x y ep)=
 Credit.rows(rn f V)(rn f H)(rn f z)(rn f n)(rn f A)(rn f B)(rn f x)(rn f y)(rn f ep).
Proof. unfold Credit.rows,Evidence.rows;cbn [rename_formula];rewrite !fact_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma store G e z n f g u v c x y p s t0 q(world:Fold.world G e)(cap:le G c(t e 8))
 (mark:derives G(Clock.mark(t e)c z))(rw:le G z(e 3))(sw:le G z(e 5))
 (op:derives G(Credit.rows(e 5)(e 6)z n f g x y p))(arg:derives G(Credit.rows(e 5)(e 6)z n u v s t0 q))
 (n0:le G n(t e 0))(f0:le G f(Storage.ceiling(t e 0)))(g0:le G g(Storage.ceiling(t e 0)))
 (u0:le G u(Storage.ceiling(t e 0)))(v0:le G v(Storage.ceiling(t e 0))):
 derives G(Evidence.packet(e 5)(e 6)z n(ap f u)(ap g v)).
Proof.
 pose(base:=Storage.ceiling(t e 0)). pose(b:=Add(Add base p)q).
 pose(first:=ArithmeticAdditionCancellation.extend_right G(Add base p)q).
 pose(small:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G base p)first).
 pose(at_height:=fun key (paid:le G(it History.mark_room key)z) k (h:k<=History.mark_room)=>
  transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone k _ h G key)paid).
 assert(fee:le G(it 674 b)z).
 { apply History.sum;[apply History.sum;[exact(History.reserve _ _ _ _ world cap mark)|apply at_height;[exact(and_right _ _ _ op)|unfold History.mark_room;lia]]|
   apply at_height;[exact(and_right _ _ _ arg)|unfold History.mark_room;lia]]. }
 exact(ManuscriptSignedApplication.Join.at_rows _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ _
 (Fold.receiver _ _ world)(Fold.six _ _ world)(and_left _ _ _ op)(and_left _ _ _ arg)
 (transitive _ _ _ _ n0(transitive _ _ _ _ (RuleStorage.carrier G(t e 0))small))
 (transitive _ _ _ _ f0 small)(transitive _ _ _ _ g0 small)(transitive _ _ _ _ u0 small)(transitive _ _ _ _ v0 small)
 (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G base p)first)(ArithmeticDigitBounds.extend_left G(Add base p)q)fee rw sw).
Qed.
Theorem write G e c z n f g u v(world:Fold.world G e)(cap:le G c(t e 8))
 (mark:derives G(Clock.mark(t e)c z))(rw:le G z(e 3))(sw:le G z(e 5))
 (op:derives G(Credit.packet(e 5)(e 6)z n f g))(arg:derives G(Credit.packet(e 5)(e 6)z n u v))
 (n0:le G n(t e 0))(f0:le G f(Storage.ceiling(t e 0)))(g0:le G g(Storage.ceiling(t e 0)))
 (u0:le G u(Storage.ceiling(t e 0)))(v0:le G v(Storage.ceiling(t e 0))):
 derives G(Evidence.packet(e 5)(e 6)z n(ap f u)(ap g v)).
Proof.
 eapply(Credit.read _ _ _ _ _ _ _ _ op);intros J k m x y ep L;rewrite Evidence.moved,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ arg)as A;rewrite Credit.moved in A.
 eapply(Credit.read _ _ _ _ _ _ _ _ A);intros I j mv s t' eq0 R;rewrite Evidence.moved,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ L)as L0;rewrite rows_ren in L0.
 pose proof(m _ mark)as first;rewrite Clock.mark_ren in first;pose proof(mv _ first)as next;rewrite Clock.mark_ren in next.
 eapply(store I(act j(act k e)));first[exact(Fold.move _ _ _ _ mv(Fold.move _ _ _ _ m world))|exact next|exact L0|exact R|
 match goal with |-derives _ (Le _ (Storage.ceiling _))=>first[pose proof(m _ f0)as h|idtac];
 clear h;let get old:=pose proof(m _ old)as h;cbn [rename_formula]in h;rewrite TagPackets.ceiling_ren in h;
 pose proof(mv _ h)as h';cbn[rename_formula]in h';rewrite TagPackets.ceiling_ren in h';exact h' in first[get f0|get g0|get u0|get v0]end|
 exact(mv _ (m _ cap))|exact(mv _ (m _ rw))|exact(mv _ (m _ sw))|exact(mv _ (m _ n0))].
Qed.
Print Assumptions write.
