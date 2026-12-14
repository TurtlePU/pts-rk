(** The original application chart supplies the source typing needed to start
    the all-depth chart. Its new observer records the very mark of the
    selected copy used by the lexical history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryChildren ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedLive
 ArithmeticFusedSelectedSpineTable ArithmeticFusedSelectedPathTable ArithmeticFusedSelectedPathStart ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedSelectedPathHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation app:=(binary TApp). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation old:=ArithmeticFusedSelectedQueryChildren.inherited. Local Abbreviation prior:=ArithmeticFusedSelectedSpineTable.model.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation operand:=ArithmeticFusedSelectedQueryCall.operand. Local Abbreviation live:=ArithmeticFusedSelectedQueryStart.active.
Local Abbreviation literal:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation book:=ArithmeticFusedSelectedPathTable.book.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation wire:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation rm:=ArithmeticCheckerFacts.model.
Local Abbreviation prepared:=ArithmeticFusedSelectedPathStart.prepared.
Lemma root_typing G X w f x T l u b (M:derives G(prior X(w 0)(w 1)(w 2)))(H:derives G(old X w(app f x)T l u b)):
 derives G(ty(obs X)(w 0)(w 1)(app f x)T).
Proof.
 eapply ArithmeticFusedSelectedQueryChildren.view;[exact H|exact M|];intros J g o m O ? ? ? ? ?.
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename.
 eapply and_left;eapply and_right;eapply and_left;exact O.
Qed.
Definition launch G X w p ctrl v d t T l u b flag priorFlag W R out
 (M:derives G(ready X))(C:derives G(cm(box w)))(O:derives G(operand v d(w 3)w priorFlag))
 (model:derives G(rm W R(Succ W)))(scope:derives G(raw R(Succ W)Scope[w 3;w 5]))
 (typed:derives G(ty(obs X)(w 0)(w 1)t T))(origin:derives G(old X w t T l u b))(cut:w 4=Zero)
 (A:derives G(live p ctrl d(w 3)u Zero))(L:derives G(literal p d(w 3)u b Zero flag))
 (go:forall J f P q history,mv G J f->q 12=rn f t->q 13=rn f l->(forall j,j<12->q j=rn f(w j))->
 let Y:=ren f X in derives J(ready Y)->derives J(cm(box q))->derives J(operand(rr f v)(rn f d)(q 3)q(rn f priorFlag))->
 derives J(prepared Y P q(rn f t)(rn f l)(rn f u)(rn f b))->derives J(book Y P q(history 29))->history 30=cap Y q->
 derives J(live history(rr f ctrl)(rn f d)(q 3)(rn f u)Zero)->derives J(literal history(rn f d)(q 3)(rn f u)(rn f b)Zero(rn f flag))->derives J(rename_formula f out)):derives G out.
Proof.
 eapply(ArithmeticFusedSelectedPathStart.allocate G X w W R out model scope).
 intros K g P mg funds;pose(Y:=ren g X);pose(vw:=rr g w).
 pose proof(mg _ M)as m0;rewrite ArithmeticSelectedStampLeaves.ready_ren in m0.
 pose proof(mg _ typed)as t0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in t0.
 pose proof(mg _ origin)as o0;rewrite ArithmeticFusedSelectedQueryChildren.inherited_ren in o0.
 eapply(ArithmeticFusedSelectedPathStart.create K Y P vw(rn g t)(rn g l)(rn g u)(rn g b)(rn g T)_ funds m0 t0 o0).
 - unfold vw,rr;rewrite cut;reflexivity.
 - intros J h q tab mh term0 stamp0 prefix pair table;unfold Y in pair,table.
   rewrite ren_comp in pair,table;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(f:=fun i=>h(g i));pose(move:=ArithmeticSourceStageSelection.compose G K J g h mg mh).
   pose(history:=wire(rr f p)tab(cap(ren f X)q)).
   assert(fixed:forall j,j<12->q j=rn f(w j))by(intros j hj;rewrite prefix by exact hj;unfold vw,rr,f;apply rename_term_comp).
   rewrite !rename_term_comp in pair.
   eapply(go J f(rp h P)q history move);[rewrite term0,rename_term_comp;reflexivity|rewrite stamp0,rename_term_comp;reflexivity|exact fixed| | | |exact pair|exact table|reflexivity| |].
   + pose proof(move _ M)as e;rewrite ArithmeticSelectedStampLeaves.ready_ren in e;exact e.
   + pose proof(move _ C)as e;rewrite ArithmeticOccurrenceCopyDescent.models_ren in e.
     unfold cm,box;cbn [Nat.add];repeat rewrite fixed by lia;exact e.
   + pose proof(move _ O)as e;rewrite ArithmeticFusedSelectedQueryCall.operand_ren in e.
     unfold operand;repeat rewrite fixed by lia;exact e.
   + pose proof(move _ A)as e;rewrite ArithmeticFusedSelectedQueryStart.active_ren in e;rewrite fixed by lia;exact e.
   + pose proof(move _ L)as e;rewrite ArithmeticFusedSelectedLive.exact_stamp_ren in e;rewrite fixed by lia;exact e.
Qed.
End ArithmeticFusedSelectedPathHistory.
Print Assumptions ArithmeticFusedSelectedPathHistory.launch.
