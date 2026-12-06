(** The cap, scopes and physical certificate labels for the first open
    application. The grade bound is the very same input term c0. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeEntry Require ProbeRaw ProbeApplication.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptProbeSeed Require Export SeedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ap t:=(TypingProgram.ap t ProbeRaw.fresh).
Definition input W R V D L K c s h c0:=And(fact R(Succ W)Scope[Zero;s])
 (And(fact R(Succ W)Scope[Zero;h])(And(DegreeCaps.cap V D s h c0 c0)(CertificateLabels.row L K c h))).
Definition rows U P X B Y J c s h c0:=And(fact P(Succ U)Scope[Succ Zero;ap s])
 (And(fact P(Succ U)Scope[Succ Zero;ap h])(And(DegreeCaps.cap X B(ap s)(ap h)c0 c0)
 (CertificateLabels.row Y J(ProbeApplication.certificate c s)(ap h)))).
Theorem from_models G z W R V D L K U P X B Y J c s h c0
 (raw:derives G(model W R(Succ W)))(caps:derives G(DegreeCaps.table V W R D))(labels:derives G(CertificateLabels.model L K))
 (target:derives G(model U P(Succ U)))(new_cap:derives G(DegreeCaps.table X U P B))(new_label:derives G(CertificateLabels.model Y J))
 (rw:fit G z W)(cw:fit G z V)(lw:fit G z L)
 (raw_room:fit G U(floor z))(cap_room:fit G X(floor z))(label_room:fit G Y(floor z))
 (old:derives G(input W R V D L K c s h c0)):derives G(rows U P X B Y J c s h c0).
Proof.
 pose proof(and_right _ _ _(and_right _ _ _ old))as pair.
 pose proof(and_left _ _ _ pair)as degree;pose proof(and_right _ _ _ pair)as label.
 pose(cs:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 label)lw).
 pose(st:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 degree)cw).
 pose(ht:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 degree)cw).
 pose(kt:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 degree)cw).
 assert(grow:derives G(Le z(floor z)))by(apply ArithmeticTermTowerBounds.increasing).
 pose(ww:=transitive _ _ _ _ rw(transitive _ _ _ _ grow raw_room)).
 pose(vx:=transitive _ _ _ _ cw(transitive _ _ _ _ grow cap_room)).
 pose(ly:=transitive _ _ _ _ lw(transitive _ _ _ _ grow label_room)).
 apply and_intro;[|apply and_intro;[|apply and_intro]].
 - exact(scoped _ _ _ _ _ _ _ raw target ww raw_room st (and_left _ _ _ old)).
 - exact(scoped _ _ _ _ _ _ _ raw target ww raw_room ht (and_left _ _ _(and_right _ _ _ old))).
 - exact(capped _ _ _ _ _ _ _ _ _ new_cap cap_room st ht kt (cap_copy _ _ _ _ _ _ _ _ _ _ _ _ raw target caps new_cap ww vx degree)).
 - exact(labelled _ _ _ _ _ _ _ new_label label_room cs st ht (label_copy _ _ _ _ _ _ _ labels new_label ly label)).
Qed.
Print Assumptions from_models.
