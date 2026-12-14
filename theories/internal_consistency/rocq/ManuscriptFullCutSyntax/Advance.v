(** Pay a successor full operand from the root, at every reached binder.
    Both hidden offset computations use the same source-relative width. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticOffsetShiftEnvelopes
 ArithmeticInterchangeCarrier ArithmeticTermTowerBounds ArithmeticScopeCarrier ArithmeticTypedSourceTreeViews
 ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.
From ManuscriptFullCutSyntax Require Bank Active Donor Next.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftOlder Require Source.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets TagInductionRules.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw V R:=(model V R(Succ V)).
Local Abbreviation row V R:=(fact R(Succ V)).
Local Abbreviation graph Q S U K:=(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)).
Definition images W:=Recover.images(Donor.scratch W).
Lemma images_ren W f:rn f(images W)=images(rn f W).
Proof. unfold images,Recover.images;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename,Donor.scratch_ren;reflexivity. Qed.
Lemma price G W:le G(images W)(Workspace.price W).
Proof.
 pose proof(Workspace.pay G(images(Var 0))(fun _=>W)W ltac:(vm_compute;lia)(fun _=>reflexive G W))as h.
 unfold images,Recover.images,Donor.scratch,Source.width in *;rewrite ArithmeticOffsetShiftEnvelopes.limit_subst in h;
 cbn [subst_term]in h;rewrite ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub in h;exact h.
Qed.
Lemma completion G W Q X (iq:le G(images W)Q)(fee:le G(Space.width W Q)X):
 le G(ArithmeticInterchangeCarrier.limit(images W))X.
Proof.
 pose proof(Workspace.pay G(ArithmeticInterchangeCarrier.limit(Var 0))(fun _=>images W)(Space.fields W Q)
 ltac:(vm_compute;lia)(fun _=>transitive _ _ _ _ iq(Space.numeric G W Q)))as h.
 unfold ArithmeticInterchangeCarrier.limit in h;rewrite ArithmeticCallSyntax.invoke_subst in h;exact(transitive _ _ _ _ h fee).
Qed.

Lemma at_scope G W A Q S U K X P n k root u
 (src:derives G(raw(Donor.scratch W)A))(replay:derives G(raw Q S))
 (offsets:derives G(graph Q S U K))(dst:derives G(raw X P))
 (iq:le G(images W)Q)(qu:le G Q U)(fee:le G(Space.width W Q)X)(sk:le G(Succ k)W)
 (sc:derives G(row(Donor.scratch W)A Scope[n;root]))(actual:derives G(Active.raised U K k root u)):
 derives G(Next.packet Q U K X P k root u).
Proof.
 pose(comp:=completion _ _ _ _ iq fee).
 eapply(Recover.tables G(Donor.scratch W));intros J f m O L mid off;rewrite Next.packet_ren.
 rewrite Donor.scratch_ren in mid,off.
 pose proof(m _ src)as s;pose proof(m _ replay)as r;pose proof(m _ dst)as out;rewrite model_rename in s,r,out;
 rewrite Donor.scratch_ren in s.
 pose proof(m _ offsets)as edges;rewrite ArithmeticOffsetShiftProgram.model_rename in edges.
 pose proof(m _ sc)as scope;rewrite fact_rename in scope;cbn [map rename_term]in scope;rewrite Donor.scratch_ren in scope.
 pose proof(m _ actual)as act;unfold Active.raised in act;cbn [rename_formula]in act;rewrite ArithmeticOffsetShiftProgram.fact_rename in act.
 pose proof(m _ comp)as limit;cbn [rename_formula]in limit;rewrite ArithmeticInterchangeCarrier.limit_rename,images_ren in limit.
 pose proof(m _ iq)as covered;cbn [rename_formula]in covered;rewrite images_ren in covered.
 exact(Next.at_tables J (Donor.scratch(rn f W))(rn f A)(images(rn f W))O L(rn f Q)(rn f S)(rn f U)(rn f K)
 (rn f X)(rn f P)(rn f n)(rn f k)(rn f root)(rn f u)s mid off r edges out(reflexive _ _)limit covered
 (transitive _ _ _ _ covered(m _ qu))(transitive _ _ _ _(m _ sk)(ArithmeticAdditionCancellation.extend_right _ _ _))scope act).
Qed.

Theorem from_donor G W R H Q S U K X P c d D t A n root marks dk k active
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))(replay:derives G(raw Q S))
 (offsets:derives G(graph Q S U K))(dst:derives G(raw X P))
 (replay_room:le G(Workspace.price W)Q)(offset_room:le G Q U)(fee:le G(Space.width W Q)X)
 (tree:derives G(row W R Tree[c;tj d D t A]))(base:derives G(row W R Natural[d;n]))
 (tag:derives G(SubjectTags.row(Storage.ceiling W)H c root marks))(level:derives G(row W R Natural[dk;Succ(Add n k)]))
 (actual:derives G(Active.raised U K k root active)):
 derives G(Next.packet Q U K X P k root active).
Proof.
 pose(iq:=transitive _ _ _ _(price G W)replay_room).
 pose(sk:=transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _
   (ArithmeticDigitBounds.extend_left G n k))(Workspace.field _ _ _ _ _ 1 level)).
 eapply(OriginalPackets.at_model G(Donor.scratch W));intros J f O m _ scratch;rewrite Donor.scratch_ren in scratch.
 rewrite Next.packet_ren.
 pose proof(m _ src)as s;pose proof(m _ replay)as r;pose proof(m _ dst)as out;rewrite model_rename in s,r,out.
 pose proof(m _ offsets)as edges;rewrite ArithmeticOffsetShiftProgram.model_rename in edges.
 pose proof(m _ tags)as tagger;rewrite TagInductionRules.model_ren in tagger.
 pose proof(m _ tree)as rooted;pose proof(m _ base)as dn;rewrite fact_rename in rooted,dn;
 cbn [map]in rooted,dn;rewrite ArithmeticTypedSourceTreeViews.tj_rename in rooted.
 pose proof(m _ tag)as selected;unfold SubjectTags.row in selected;rewrite fact_rename in selected;
 cbn [map rename_term]in selected;rewrite TagPackets.ceiling_ren in selected.
 pose(sc:=Donor.scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ s tagger scratch(ArithmeticDigitBounds.extend_left _ _ _)rooted dn selected).
 pose proof(m _ iq)as covered;cbn [rename_formula]in covered;rewrite images_ren in covered.
 pose proof(m _ actual)as act;unfold Active.raised in act;cbn [rename_formula]in act;rewrite ArithmeticOffsetShiftProgram.fact_rename in act.
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;unfold Space.width,Workspace.price,Space.fields in paid;
 rewrite ArithmeticTermTowerBounds.iterate_rename in paid;cbn [rename_term]in paid;rewrite !TagPackets.ceiling_ren in paid.
 exact(at_scope _ _ _ _ _ _ _ _ _ _ _ _ _ scratch r edges out covered(m _ offset_room)paid(m _ sk)sc act).
Qed.
Theorem read G Q U K X P k root u Z (packet:derives G(Next.packet Q U K X P k root u))
 (use:forall J f,mv G J f->forall v,le J v(rn f Q)->derives J(Bank.lift(rn f X)(rn f P)(rn f u)v)->
  derives J(Active.raised(rn f U)(rn f K)(Succ(rn f k))(rn f root)v)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply ex_elim;[exact packet|].
 match goal with |-derives (?T :: ?J) _ => pose(m:=ArithmeticSourceModelWitnesses.under_binder G T);
 pose(all:=here J T);pose(p:=and_right _ _ _ all) end.
 exact(use _ _ m(Var 0)(and_left _ _ _ all)(and_right _ _ _ p)(or_right _ _ _(and_left _ _ _ p))).
Qed.
Print Assumptions price.
Print Assumptions from_donor.
Print Assumptions read.
