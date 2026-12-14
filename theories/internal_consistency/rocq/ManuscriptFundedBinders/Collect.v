(** Open a finite interval of independent physical image packets. The
    continuation sees one renaming, and keeps previously selected wires. *)
From Stdlib Require Import List Lia Arith.Compare_dec Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticOffsetShiftProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedImages Require Packet.
From ManuscriptFormationGraph Require CutSpine.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition point mode (e w:env) n t y:=And(Le y(e 7))
 (And(CutSpine.act_term mode e(w 5)(w 4)t y)(fact(e 6)(Succ(e 5))Scope[n;y])).
Definition selected mode (e:env)(ws:nat->env)(ns a:env) f i y:=point mode(act f e)(act f(ws i))(rn f(ns i))(rn f(a i))y.
Lemma point_ren mode e w n t y f:rename_formula f(point mode e w n t y)=point mode(act f e)(act f w)(rn f n)(rn f t)(rn f y).
Proof. destruct mode;unfold point,CutSpine.act_term,ArithmeticOffsetShiftProgram.fact;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma composed mode e ws ns a f i y g:rename_formula g(selected mode e ws ns a f i y)=selected mode e ws ns a(fun j=>g(f j))i(rn g y).
Proof. unfold selected;rewrite point_ren;destruct mode;unfold point,CutSpine.act_term,act;
 cbv beta;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Theorem fill G mode e ws ns a start finish Z
 (ask:forall i,start<=i<finish->derives G(Packet.result mode e(ws i)(ns i)(a i)))
 (use:forall J f im,mv G J f->(forall i,start<=i<finish->derives J(selected mode e ws ns a f i(im i)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(loop:forall fuel J f (m:mv G J f) pos (im:env),start<=pos->finish<=pos+fuel->
   (forall i,start<=i<pos->derives J(selected mode e ws ns a f i(im i)))->derives J(rename_formula f Z)).
 { induction fuel as [|fuel ih];intros J f m pos im lo hi past.
   - apply(use J f im m);intros i idx;apply past;lia.
   - destruct (lt_dec pos finish)as [todo|done];[|apply(use J f im m);intros i idx;apply past;lia].
     pose proof(m _ (ask pos ltac:(lia)))as pkt;rewrite Packet.moved in pkt.
     eapply(Packet.read _ _ _ _ _ _ _ pkt);intros K g v y bound action scope.
     assert(join:mv G K(fun i=>g(f i)))by(intros X proof;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply v,m,proof).
     rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(ih K(fun i=>g(f i)) join (S pos)(fun i=>if Nat.eq_dec i pos then y else rn g(im i)));[lia|lia|].
     intros i idx;destruct(Nat.eq_dec i pos)as [->|different].
     + destruct mode;unfold CutSpine.act_term in action;unfold selected,point,CutSpine.act_term,act;cbv beta;unfold act in bound,action,scope;cbv beta in bound,action,scope;
       repeat rewrite ArithmeticEquality.rename_term_comp in bound;
       repeat rewrite ArithmeticEquality.rename_term_comp in scope;repeat rewrite ArithmeticEquality.rename_term_comp in action;
       exact(and_intro _ _ _ bound(and_intro _ _ _ action scope)).
     + rewrite <-composed;apply v,past;lia.
 }
 assert(unit:mv G G id)by(intros X pr;rewrite ArithmeticInductionSyntax.rename_identity;exact pr).
 rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(loop finish G id unit start(fun _=>Zero));try lia.
Qed.
Print Assumptions fill.
