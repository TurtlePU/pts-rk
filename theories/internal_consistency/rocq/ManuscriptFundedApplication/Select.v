(** Assemble both modes of the original application at the caller's tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptCutOffset Require Allocate Bank Actions Guard Hidden.
From ManuscriptCutScope Require Endpoint Board.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedApplication Require Images Replay Weak Cut Packed Site.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Local Ltac carry D F m:=let p:=fresh "site" in let q:=fresh "visible" in
 pose(p:=Site.move _ _ _ _ _ _ _ _ _ _ _ _ m D);
 pose(q:=Site.visible_move _ _ _ _ _ _ _ _ _ _ m F);clearbody p q;let d0:=fresh "earlier" in let f0:=fresh "prior" in rename D into d0;rename F into f0;rename p into D;rename q into F.

Theorem cut G e w a tape Y seed base g fn arg (D:Site.data G true e w a tape Y seed base g)
 (F:Site.visible G true e w a Y fn arg):derives G(Packed.result true e w a Y).
Proof.
 pose(root:=Site.roots D);pose(fee:=Site.fees D).
 eapply(ManuscriptCutScope.Endpoint.from_frame G false e w a tape seed base _ (Site.setup D)(Site.geo D)(Site.trace D));
 [part root|part root|part root|part fee|exact(Site.guard D)|exact(Site.src_depth F)|].
 intros J f mv S T A B l bank;rewrite Packed.result_ren.
 carry D F mv;destruct F as [same ctx name op val result].
 pose(depth:=Site.depth D same);pose(num:=Depth.current depth).
 eapply Packed.put; eapply Cut.select;
 [exact(Site.old D)|exact(Site.dest D)|exact(Site.guard D)|exact bank|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _(Site.setup D)))))|exact(Site.tip D)|
 exact num|exact(Site.context_at D _ num)|exact same|exact ctx|exact name|exact op|exact val|exact result].
Qed.

Theorem from_product G e v w a tape Y seed base g fn arg (D:Site.data G false e w a tape Y seed base g)
 (F:Site.visible G false e w a Y fn arg)(bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 y (image:derives G(CutSpine.act_term false e(w 5)(w 4)(pi(a 4)(a 5))y)):
 derives G(Packed.result false e w a Y).
Proof.
 eapply(Weak.split _ _ _ _ _ _ _ _ (Site.physical D)image);intros J f A B mv dom fam prod;rewrite Packed.result_ren.
 pose proof(mv _ bank)as b;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,Hidden.bank_ren in b.
 carry D F mv; destruct F as [same ctx name op val result].
 pose(dep:=Site.depth D same);pose(num:=Depth.current dep);pose(fee:=Site.fees D).
 eapply Packed.put;eapply Weak.select;
 [exact(Site.old D)|exact(Site.guard D)|exact b|exact(Site.physical D)|exact(Depth.cutoff dep)|exact(and_right _ _ _(Depth.amount dep))|
 part fee|part fee|exact(Site.tip D)|exact num|exact(Site.context_at D _ num)|exact same|exact ctx|exact name|exact op|exact val|exact result|
 exact dom|exact fam|exact prod].
Qed.

Theorem with_bank G e v w a tape Y seed base g fn arg (D:Site.data G false e w a tape Y seed base g)
 (F:Site.visible G false e w a Y fn arg)(bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))):
 derives G(Packed.result false e w a Y).
Proof.
 pose(dep:=Site.depth D(Site.src_depth F));pose(fee:=Site.fees D).
 eapply(Hidden.choose G e v(a 2)(w 5)(w 4)(pi(a 4)(a 5))_ bank(Site.physical D));
 [part fee|exact(and_right _ _ _(Depth.amount dep))|exact(Depth.cutoff dep)|
 exact(Weak.product_scope G e a v(Site.product D)(Site.guard D)(Site.old D)bank)|].
 intros J f mv y b bound image;rewrite Packed.result_ren;rewrite ArithmeticBinaryConstructors.binary_rename in image.
 carry D F mv;exact(from_product _ _ _ _ _ _ _ _ _ _ _ _ D F b y image).
Qed.
Theorem weak G e w a tape Y seed base g fn arg (D:Site.data G false e w a tape Y seed base g)
 (F:Site.visible G false e w a Y fn arg):derives G(Packed.result false e w a Y).
Proof.
 pose(fee:=Site.fees D).
 eapply(Allocate.with_bank G(e 1)(e 5)(e 6)_ (Site.dest D));[part fee|].
 intros J f mv v bank;rewrite Packed.result_ren;carry D F mv.
 exact(with_bank _ _ _ _ _ _ _ _ _ _ _ _ D F bank).
Qed.
Theorem at_layout G mode e w a tape Y seed base g (D:Site.data G mode e w a tape Y seed base g):
 derives G(Packed.result mode e w a Y).
Proof.
 eapply(Images.read _ _ _ _ _ _ _ (Site.dest D)(Site.physical D)(Site.syntax D));intros J f fn arg mv d cx l op val result.
 rewrite Packed.result_ren;pose(next:=Site.move _ _ _ _ _ _ _ _ _ _ _ _ mv D).
 pose(img:=Site.Visible J mode(act f e)(act f w)(act f a)(rn f Y)fn arg d cx l op val result).
 destruct mode;[eapply cut|eapply weak];[exact next|exact img|exact next|exact img].
Qed.
Print Assumptions at_layout.
