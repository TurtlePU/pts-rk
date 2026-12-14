(** After opening the selected key, return its physical pair together with
    the exact formation used to build the child request. *)
From Stdlib Require Import List.
From ManuscriptFinalChild Require Stage Select Bank.
From ManuscriptWholePair Require Schema Request.
From ManuscriptFormationOffer Require Measured.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation tr:=Schema.trace.
Definition chosen e d C T p u:=Measured.data(Trace.target(tr e)(e 1)d C T p)u.
Lemma chosen_ren e d C T p u f:
 rename_formula f(chosen e d C T p u)=chosen(act f e)(rn f d)(rn f C)(rn f T)(rn f p)(act f u).
Proof.
 unfold chosen,Measured.data;cbn [rename_formula];rewrite Choice.formed_ren.
 unfold Depth.tree;rewrite DepthView.row_ren;reflexivity.
Qed.
Definition pair(v:env)n D E x l(u:env)q:=CertificateLabels.paired(v 19)(v 20)(v 17)(v 18)n D E q x l(u 2)(u 4).
Definition use G e v p d C T n D E x l Z:=forall J f,mv G J f->forall z u q,
 derives J(Request.stage(tr(act f e))(rn f p)z)->le J(it 512 z)(rn f(v 22))->
 derives J(chosen(act f e)(rn f d)(rn f C)(rn f T)(rn f p)u)->le J q z->
 derives J(pair(act f v)(rn f n)(rn f D)(rn f E)(rn f x)(rn f l)u q)->
 derives J(rename_formula f Z).
Theorem capture G e v p d C T n D E x l Z (go:use G e v p d C T n D E x l Z)
 J f(m:mv G J f) z u w
 (stage:derives J(Request.stage(tr(act f e))(rn f p)z))(hi:le J(it 512 z)(rn f(v 22)))
 (sel:derives J(chosen(act f e)(rn f d)(rn f C)(rn f T)(rn f p)u))
 (result:derives J(Request.result w))(at_digit:w 22=z)
 (same:forall g q, Request.pair(act g w)q=
   pair(act(fun i=>g(f i))v)(rn (fun i=>g(f i)) n)(rn (fun i=>g(f i)) D)(rn (fun i=>g(f i)) E)
    (rn(fun i=>g(f i))x)(rn(fun i=>g(f i))l)(act g u)q):
 derives J(rename_formula f Z).
Proof.
 eapply(Request.read J w _ result);intros I g h q price row.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I _ (Select.compose _ _ _ _ _ m h)(rn g z)(act g u)q).
 - pose proof(h _ stage)as got;rewrite Stage.stage_ren in got.
   unfold Request.stage,act,Schema.trace in got|-*;rewrite !ArithmeticEquality.rename_term_comp in got;exact got.
 - pose proof(h _ hi)as got;cbn[rename_formula]in got;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in got;exact got.
 - pose proof(h _ sel)as got;rewrite chosen_ren in got;unfold chosen,Measured.data,Trace.target,Schema.trace,act in got|-*;
   cbn[nth]in got|-*;rewrite !ArithmeticEquality.rename_term_comp in got;exact got.
 - rewrite at_digit in price;exact price.
 - rewrite same in row;exact row.
Qed.
Print Assumptions capture.
