(** Write the selected certificate at the actual 1280/1536/1792 widths.
    The donor widths and the label term do not enter its size bound. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptRoundPropagation Require Room.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptCompactEntry Require Endpoint.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require Shell Compact.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation paired := CertificateLabels.paired.

Record rooms G v U X Y : Type := {
 raw_room : le G (Room.raw v) U;
 six_room : le G (Room.six v) X;
 label_room : le G (Room.marks v) Y
}.
Arguments raw_room {_ _ _ _ _}.
Arguments six_room {_ _ _ _ _}.
Arguments label_room {_ _ _ _ _}.

Theorem install G W R V H L K W0 R0 V0 H0 v U P X S Y M n D E c s h T B g l r e base old d
 (src : Models.models G W R V H L K)
 (orig : derives G (model W0 R0 (Succ W0)))
 (eqs : derives G (TypingProgram.model V0 R0 (Succ W0) H0))
 (dst : Models.models G U P X S Y M) (space : rooms G v U X Y)
 (child : derives G (paired L K V H n D E c s h T g))
 (left : derives G (Edge.code V0 H0 n T l)) (right : derives G (Edge.code V0 H0 n B r))
 (signed : derives G (Edge.tree V0 H0 n e l r))
 (base_fit : le G base v) (old_fit : le G old v)
 (visible : Install.fit G (it 768 v) [n;D;E;s;B;g])
 (fields : Install.fit G (Double.ceiling d) [T;B;c;e])
 (account : le G (Shell.height d) (Composition.weight base old)) :
 derives G (And (Composition.ticket base old (Shell.key T B c e))
   (paired Y M X S n D E (Shell.key T B c e) s h B g)).
Proof.
 pose (price := transitive _ _ _ _ (Shell.charge _ _ _ _ _ _ fields) (Double.mono _ _ _ account)).
 apply and_intro; [exact price|].
 eapply (Compact.write G W R V H L K W0 R0 V0 H0); [exact src|exact orig|exact eqs|exact dst|
   exact child|exact left|exact right|exact signed| | | | ].
 - pose (lim := transitive _ _ _ _ price (Composition.width _ _ _ _ base_fit old_fit)).
   pose (widen := ArithmeticTermTowerBounds.height_monotone 32 768 ltac:(lia) G v).
   apply (Conversion.cons_fit G (it 768 v)); [apply visible; cbn; auto|].
   apply Conversion.cons_fit; [apply visible; cbn; auto|].
   apply Conversion.cons_fit; [apply visible; cbn; auto|].
   apply Conversion.cons_fit; [exact (transitive _ _ _ _ lim widen)|].
   intros x inside; apply visible; right; right; right; exact inside.
 - eapply transitive; [|exact (raw_room space)].
   unfold Endpoint.width, Room.raw; rewrite <-ArithmeticTermTowerBounds.iterate_add; apply reflexive.
 - eapply transitive; [|exact (six_room space)].
   unfold Endpoint.width, Room.six; rewrite <-ArithmeticTermTowerBounds.iterate_add;
   apply ArithmeticTermTowerBounds.height_monotone; lia.
 - eapply transitive; [|exact (label_room space)].
   unfold Room.marks; rewrite <-ArithmeticTermTowerBounds.iterate_add;
   apply ArithmeticTermTowerBounds.height_monotone; lia.
Qed.
Print Assumptions install.
