(** The source checker and the tower used to fund erasure may be chosen
    independently. This lets the beta case read a regenerated original row. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require ErasedCut BetaFamily BetaSites Midpoint SmallReceiver StagePrices StagePacket.
From ManuscriptSourceCoherence Require UntaggedRows SubstituteState.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds
 ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation sites:=Midpoint.sites.
Local Abbreviation red:=SignedRows.redex.

Lemma target G W z (fits:derives G(Le W z)):
 derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)(SmallReceiver.raw z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticRawSubstitutionModelSyntax.target(Var 0))
  G(fun _=>W)z(fun _=>fits))as bill;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in bill.
 eapply transitive;[exact bill|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.

Theorem construct (agree:ErasedCut.agrees) G Q O Tag W R V H z n A b u y
 (e:=sites Q Tag W R V H)(orig:derives G(raw Q O))(tables':derives G(tables e))
 (cover:derives G(Le(Midpoint.fee Q)W))(width:derives G(Le W z))
 (sc:derives G(fact O(Succ Q)Scope[n;u]))(cut:derives G(fact O(Succ Q)Substitute[Zero;u;b;y])):
 derives G(StagePacket.packet e(SmallReceiver.budget z)n(red A b u)y).
Proof.
 apply SmallReceiver.run;intros J f P K move group.
 rewrite BetaSites.red_ren.
 pose proof(move _ tables')as ts;rewrite tables_ren in ts.
 pose(dst:=SmallReceiver.original _ _ _ _ group).
 pose(wide:=transitive _ _ _ _ (move _ width)(ArithmeticTermTowerBounds.increasing 512 J(rn f z))).
 eapply BetaFamily.realize;[exact ts|exact dst|exact(SmallReceiver.big _ _ _ _ group)|exact wide| |].
 - apply StagePrices.advance;vm_compute;lia.
 - intros I g h v l a w r lift body arg out.
   pose(k:=fun i=>g(f i)).
   assert(m:mv G I k)by(intros B p;unfold k;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(lift _ (move _ p))).
   pose proof(m _ orig)as base;rewrite model_rename in base.
   pose proof(m _ tables')as st;rewrite tables_ren in st.
   pose proof(m _ cover)as fee;cbn[rename_formula]in fee;rewrite Midpoint.fee_ren in fee.
   pose proof(m _ sc)as scope;pose proof(m _ cut)as sub;rewrite fact_rename in scope,sub.
   pose proof(lift _ dst)as dst';rewrite model_rename in dst'.
   pose proof(lift _ (target J (rn f W)(rn f z)(move _ width)))as room;
    cbn[rename_formula]in room;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,ArithmeticEquality.rename_term_comp in room.
   unfold e in st,body,arg,out.
   unfold act,sites,Midpoint.sites in st,body,arg,out;cbn[nth]in st,body,arg,out.
   eapply(ErasedCut.selected agree I (rn k Q)(rn k O)(rn k Tag)(rn k W)(rn k R)(rn k V)(rn k H)
     _ _ (rn k n)(rn k u)(rn k b)(rn k y) _ _ _ _ _ _ base).
   + unfold tables,Midpoint.sites in st|-*;cbn[nth]in *;rewrite <-SubstituteState.width_ren;exact st.
   + exact dst'.
   + exact fee.
   + exact room.
   + exact scope.
   + exact sub.
   + unfold site,Midpoint.sites in arg|-*;cbn[nth]in arg|-*;rewrite <-SubstituteState.width_ren;repeat rewrite ArithmeticEquality.rename_term_comp in arg;exact arg.
   + unfold site,Midpoint.sites in body|-*;cbn[nth]in body|-*;rewrite <-SubstituteState.width_ren;repeat rewrite ArithmeticEquality.rename_term_comp in body;exact body.
   + unfold site,Midpoint.sites in out|-*;cbn[nth]in out|-*;rewrite <-SubstituteState.width_ren;repeat rewrite ArithmeticEquality.rename_term_comp in out;exact out.
Qed.
Print Assumptions construct.
