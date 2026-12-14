(** The full conversion constructor for a one-place insertion, including
    its signed equality and both new erasure rows in the fixed receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptOperandWeakening Require CertificatePrice Install Result Equations ConversionNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Definition term_eq_dec(x y:term):{x=y}+{x<>y}. Proof. decide equality;apply PeanoNat.Nat.eq_dec. Defined.
Lemma cons_fit G b x xs (P:derives G(Le x b))(Q:Install.fit G b xs):Install.fit G b(x::xs).
Proof. intros v occ;destruct(term_eq_dec x v)as [->|neq];[exact P|apply Q;cbn[In]in occ;tauto]. Qed.
Lemma nil_fit G b:Install.fit G b []. Proof. intros v bad;contradiction. Qed.
Lemma assemble G a V H n D E s h g k A B A' B' p e q x y w (F:derives G(funded a))
 (labels:derives G(CertificateLabels.model V H))(labelroom:derives G(Le(Workspace.price(a 6))V))
 (old:derives G(Le(node CConversion[A;B;p;e])(a 0)))
 (fields:Install.fit G(a 6)[Succ n;D;E;s;h;g])
 (la:derives G(graph(a 6)(a 7)k A A'))(rb:derives G(graph(a 6)(a 7)k B B'))
 (price:derives G(Le q(bound p)))(child:derives G(CertificateLabels.paired V H(a 10)(a 11)(Succ n)D E q s h A' g))
 (eqs:derives G(Equations.facts(a 6)(a 10)(a 11)n A' B' e x y w)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CConversion[A;B;p;e])s h B' g).
Proof.
 pose(M:=base _ _ F);pose(smallA:=ShiftFrame.size _ _ _ _ _ _ (shift_raw _ _ M)la);pose(smallB:=ShiftFrame.size _ _ _ _ _ _ (shift_raw _ _ M)rb).
 pose(bx:=L _ _ _ eqs);pose(by0:=L _ _ _(R _ _ _ eqs));pose(rem:=R _ _ _(R _ _ _ eqs));pose(smallw:=L _ _ _ rem).
 pose(recs:=R _ _ _ rem).
 assert(cost:derives G(Le(node CConversion[A';B';q;w])(bound(node CConversion[A;B;p;e])))).
 { apply CertificatePrice.node_price;repeat first[assumption|apply CertificatePrice.empty|apply CertificatePrice.extend]. }
 pose(paid:=RawBuild.written_room _ a _ _ M old cost).
 assert(inside:forall i,i<4->derives G(Le(nth i[A';B';q;w]Zero)(a 6))).
 { intros i lt;eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply child_code;exact lt|exact paid]. }
 apply(ConversionNode.written G (a 10)(a 11)(a 8)(a 9)V H(a 6)(Succ n)D E s h g A B p e A' B' q w x y
 (target_six _ _ M)labels(six_room _ _ M)labelroom).
 - pose(fa:=inside 0 ltac:(lia));pose(fb:=inside 1 ltac:(lia));pose(fp:=inside 2 ltac:(lia));pose(fe:=inside 3 ltac:(lia));repeat match goal with |-Install.fit _ _ (_::_)=>apply cons_fit | |-Install.fit _ _ []=>apply nil_fit end.
   all:first[assumption|apply fields;cbn[In];tauto].
 - exact smallA. - exact smallB. - exact price. - exact smallw. - exact child.
 - exact(L _ _ _ recs). - exact(L _ _ _(R _ _ _ recs)). - exact(R _ _ _(R _ _ _ recs)).
Qed.
Lemma room_ren b f:rn f(Workspace.price b)=Workspace.price(rn f b).
Proof. unfold Workspace.price;apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Lemma labels_ren V H f:rename_formula f(CertificateLabels.model V H)=CertificateLabels.model(rn f V)(rn f H).
Proof. unfold CertificateLabels.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma mapped_fit G J f b xs(m:TypingViews.moves G J f)(P:Install.fit G b xs):Install.fit J(rn f b)(map(rn f)xs).
Proof. induction xs as [|x xs ih];[apply nil_fit|apply cons_fit].
 - exact(m _ (P x(or_introl eq_refl))).
 - apply ih;intros t occ;apply P;right;exact occ.
Qed.
Local Ltac move_frame m f F labels labelroom old fields la rb:=
 pose proof(m _ F)as f1;rewrite funded_ren in f1;
 pose proof(m _ labels)as hm;rewrite labels_ren in hm;
 pose proof(m _ labelroom)as room;cbn[rename_formula]in room;rewrite room_ren in room;
 pose proof(m _ old)as ob;cbn[rename_formula]in ob;rewrite LabelViews.code_ren in ob;
 pose(fits:=mapped_fit _ _ _ _ _ m fields);
 pose proof(m _ la)as sa;pose proof(m _ rb)as sb;rewrite graph_ren in sa,sb.
Lemma with_child G a V H n D E s h g k A B A' B' p e q (F:derives G(funded a))
 (labels:derives G(CertificateLabels.model V H))(labelroom:derives G(Le(Workspace.price(a 6))V))
 (old:derives G(Le(node CConversion[A;B;p;e])(a 0)))
 (fields:Install.fit G(a 6)[Succ n;D;E;s;h;g])
 (la:derives G(graph(a 6)(a 7)k A A'))(rb:derives G(graph(a 6)(a 7)k B B'))
 (price:derives G(Le q(bound p)))(child:derives G(CertificateLabels.paired V H(a 10)(a 11)(Succ n)D E q s h A' g))
 (eqs:derives G(Equations.packet(a 6)(a 10)(a 11)n A' B' e)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CConversion[A;B;p;e])s h B' g).
Proof.
 eapply(Equations.open_packet _ _ _ _ _ _ _ _ _ eqs);intros J f m x y w parts;rewrite Result.proof_ren,LabelViews.code_ren.
 move_frame m f F labels labelroom old fields la rb.
 pose proof(m _ child)as c;rewrite Result.pair_ren in c.
 exact(assemble J(mapped(rn f)a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 hm room ob fits sa sb(m _ price)c parts).
Qed.
Theorem step G a V H n D E s h g k A B A' B' p e x y (F:derives G(funded a))
 (labels:derives G(CertificateLabels.model V H))(labelroom:derives G(Le(Workspace.price(a 6))V))
 (old:derives G(Le(node CConversion[A;B;p;e])(a 0)))
 (fields:Install.fit G(a 6)[Succ n;D;E;s;h;g])(kn:derives G(Le k n))
 (la:derives G(graph(a 6)(a 7)k A A'))(rb:derives G(graph(a 6)(a 7)k B B'))
 (left:derives G(erases(a 0)(a 1)n A x))(right:derives G(erases(a 0)(a 1)n B y))
 (signed:derives G(ShiftFrame.raw(a 0)(a 1)Tree[n;e;x;y]))
 (child:derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E p s h A' g)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)D E(node CConversion[A;B;p;e])s h B' g).
Proof.
 pose(parts:=Equations.construct G a n k A B A' B' x y e F kn left right signed la rb).
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ child);intros J f m q price c;rewrite Result.proof_ren,LabelViews.code_ren.
 move_frame m f F labels labelroom old fields la rb.
 pose proof(m _ parts)as eqs;rewrite Equations.packet_ren in eqs.
 exact(with_child J(mapped(rn f)a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f1 hm room ob fits sa sb price c eqs).
Qed.
Print Assumptions step.
