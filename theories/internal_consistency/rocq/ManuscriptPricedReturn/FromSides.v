(** Install at the caller's classifier.  The two substitutions may differ
    in their dependent bodies as well as in their operands. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticTermTowerBounds.
From ManuscriptReachSetup Require Models.
From ManuscriptOperandWeakening Require Install Conversion Result.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptRoundPropagation Require Room.
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptPricedJoin Require Family Private.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedErasure Require Erasure.
From ManuscriptPricedReturn Require Shell Schedule Heights Payment Judgment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation paired := CertificateLabels.paired.

Lemma move_rooms G J f v U X L (m:TypingViews.moves G J f)(space:Schedule.rooms G v U X L):
 Schedule.rooms J (rn f v) (rn f U) (rn f X) (rn f L).
Proof.
 destruct space as [r s l];constructor;
 first [pose proof(m _ r) as b|idtac];cbn [rename_formula] in *.
 - unfold Room.raw in *;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - pose proof(m _ s)as b1;cbn [rename_formula] in b1;unfold Room.six in *;
   rewrite ArithmeticTermTowerBounds.iterate_rename in b1;exact b1.
 - pose proof(m _ l)as b1;cbn [rename_formula] in b1;unfold Room.marks in *;
   rewrite ArithmeticTermTowerBounds.iterate_rename in b1;exact b1.
Qed.

Theorem install G W R V H L K W0 R0 V0 H0 U P X S Z M v n D E c s marks g
 u B T w b oldU B0 Y o t eb eu base old pool
 (src:Models.models G W R V H L K)(orig:derives G(model W0 R0(Succ W0)))
 (eqs:derives G(TypingProgram.model V0 R0(Succ W0)H0))
 (dst:Models.models G U P X S Z M)(room:Schedule.rooms G v U X Z)
 (child:derives G(paired L K V H n D E c s marks T g))
 (left:derives G(Cuts.side V0 H0 W0 R0 n u B T w b))
 (right:derives G(Cuts.side V0 H0 W0 R0 n oldU B0 Y o t))
 (body:derives G(Edge.tree V0 H0(Succ n)eb b t))(arg:derives G(Edge.tree V0 H0 n eu w o))
 (base_fit:le G base v)(old_fit:le G old v)
 (visible:Install.fit G(it 768 v)[n;D;E;s;Y;g])
 (fields:Install.fit G(Q(Payment.inputs pool))[u;B;oldU;B0])
 (keys:Install.fit G(Q(Payment.erased pool))[eb;eu])
 (child_price:le G c(Q(Payment.written pool)))
 (pos:le G(Succ Zero)pool)
 (account:le G(Shell.height(Payment.written pool))(Composition.weight base old)):
 derives G(Judgment.judgment X S Z M n D E s marks Y g base old).
Proof.
 pose(lc:=and_right _ _ _ left);pose(rc:=and_right _ _ _ right).
 pose(operand:=and_left _ _ _ left);pose(family:=and_left _ _ _ lc).
 pose(old_operand:=and_left _ _ _ right);pose(old_family:=and_left _ _ _ rc).
 assert(cut_price:forall u0 b0 y,derives G(fact R0(Succ W0)ArithmeticCheckerProgram.ArithmeticCheckerProgram.Substitute[Zero;u0;b0;y])->
   le G u0(Q(Payment.inputs pool))->le G b0(Q(Payment.inputs pool))->le G y(Q(Payment.written pool))).
 { intros. eapply transitive;[eapply Cut.accepted;eassumption|apply Double.mono,Payment.cut]. }
 Local Ltac field hs := (apply hs;cbn [In];auto 6).
 assert(tp:le G T(Q(Payment.written pool)))by(eapply cut_price;[exact(and_right _ _ _ lc)|field fields|field fields]).
 assert(yp:le G Y(Q(Payment.written pool)))by(eapply cut_price;[exact(and_right _ _ _ rc)|field fields|field fields]).
 assert(erase:forall n0 t0 y,derives G(Edge.code V0 H0 n0 t0 y)->le G t0(Q(Payment.inputs pool))->
    le G y(Q(Payment.erased pool))).
 { intros. eapply transitive;[eapply Erasure.bound;eassumption|apply Double.mono,Payment.code,pos]. }
 eapply (Private.construct G V0 H0 W0 R0 n u B T w b oldU B0 Y o t eb eu (Payment.erased pool) _
   orig eqs left right body arg).
 - apply(erase _ _ _ family);field fields.
 - apply(erase _ _ _ operand);field fields.
 - apply(erase _ _ _ old_family);field fields.
 - apply(erase _ _ _ old_operand);field fields.
 - field keys.
 - field keys.
 - intros J f mv raw table six cert l r e rm sm bill tl yr edge.
   rewrite Judgment.judgment_ren.
   pose proof(mv _ child)as cp;rewrite Result.pair_ren in cp.
   pose proof (Conversion.mapped_fit _ _ _ _ _ mv visible) as fit;
    rewrite ArithmeticTermTowerBounds.iterate_rename in fit.
   pose proof(mv _ (Payment.family G pool pos))as fb.
   assert(ep:le J e (Q(Payment.written(rn f pool)))).
   { eapply transitive;[exact bill|apply Double.mono;exact fb]. }
   assert(paid:Install.fit J(Q(Payment.written(rn f pool)))[rn f T;rn f Y;rn f c;e]).
   { repeat apply Conversion.cons_fit;first [exact(mv _ tp)|exact(mv _ yp)|exact(mv _ child_price)|exact ep|apply Conversion.nil_fit]. }
   pose(receipt:=Schedule.install J _ _ _ _ _ _ raw table six cert (rn f v) _ _ _ _ _ _
     _ _ _ _ _ _ _ _ _ l r e (rn f base)(rn f old)(Payment.written(rn f pool))
     (Models.move _ _ _ _ _ _ _ _ _ mv src)rm sm(Models.move _ _ _ _ _ _ _ _ _ mv dst)
     (move_rooms _ _ _ _ _ _ _ mv room)cp tl yr edge(mv _ base_fit)(mv _ old_fit)fit paid(mv _ account)).
   exact(Judgment.put _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ receipt)(and_right _ _ _ receipt)).
Qed.
Print Assumptions install.
