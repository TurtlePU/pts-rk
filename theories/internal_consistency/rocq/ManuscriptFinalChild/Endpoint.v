(** Open the child classifier and digit, then enter the actual recursive
    typing call at the chosen telescope. Request.read opens its paired key. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChild Require Bank Stage Select Prepare Receiver Invoke.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptFormationOffer Require Measured.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition child f d C s T x l a r z:=ManuscriptFinalChild.Bank.layout(rn f d)(rn f C)(rn f s)(rn f T)(rn f x)(rn f l)a r z.
Theorem at_port G e c v k a b i j x l d C s T Z (edge:Children.port k i j x l)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)(calls:Walk.children G e k a b)
 (req:derives G(Request.inputs(t e)(e 1)c v))
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 (use:forall J f,mv G J f->forall z u,
   let p:=rn f(SelectedNode.subtree k b i) in
   derives J(Request.stage(t(act f e))p z)->
   le J(it 512(rn f(t e 0)))z->le J(it 512 z)(rn f(v 22))->
   derives J(Measured.data(Trace.target(t(act f e))(rn f(e 1))(rn f d)(rn f C)(rn f T)p)u)->
   (forall r,ManuscriptFinalChild.Bank.ready J(act f e)(rn f d)(rn f C)r z->
    derives J(Request.result(child f d C s T(b x)(b l)u r z)))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Select.open_port G e c v k a b i j x l d C s T 512 Z edge ltac:(vm_compute;lia) world site req judgment).
 intros J f m z u;cbv zeta;intros stage low high formed.
 apply(use J f m z u stage low high formed);intros r bank.
 exact(Invoke.at_slot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge world site calls req judgment J f m z u r stage formed bank).
Qed.
Lemma prefix_move G J f e v d C n D E (m:mv G J f)
 (tel:derives G(ManuscriptFinalChild.Bank.prefix(t e)(e 1)d C(Receiver.resident e v n D E))):
 derives J(ManuscriptFinalChild.Bank.prefix(t(act f e))(rn f(e 1))(rn f d)(rn f C)
   (Receiver.resident(act f e)(act f v)(rn f n)(rn f D)(rn f E))).
Proof.
 pose proof(m _ tel)as tx;unfold ManuscriptFinalChild.Bank.prefix,Request.prefix in tx;cbn [rename_formula]in tx.
 rewrite !fact_rename,Contract.context_ren in tx;exact tx.
Qed.
Theorem at_prefix G e c v k a b i j x l d C s T n D E Z (edge:Children.port k i j x l)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)(calls:Walk.children G e k a b)
 (req:derives G(Request.inputs(t e)(e 1)c v))(fit:forall i,15<=i<21->le G(v i)(e 0))
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 (tel:derives G(ManuscriptFinalChild.Bank.prefix(t e)(e 1)d C(Receiver.resident e v n D E)))
 (terms:le G D(Receiver.base(t e 0)))(grades:le G E(Receiver.base(t e 0)))
 (use:forall J f,mv G J f->forall z u,
   let p:=rn f(SelectedNode.subtree k b i) in
   let r:=Receiver.resident(act f e)(act f v)(rn f n)(rn f D)(rn f E) in
   derives J(Request.stage(t(act f e))p z)->le J(it 512 z)(rn f(v 22))->
   derives J(Measured.data(Trace.target(t(act f e))(rn f(e 1))(rn f d)(rn f C)(rn f T)p)u)->
   derives J(Request.result(child f d C s T(b x)(b l)u r z))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_port G e c v k a b i j x l d C s T Z edge world site calls req judgment).
 intros J f m z u;cbv zeta;intros stage low high formed invoke.
 pose proof(m _ req)as query;rewrite Schema.inputs_ren in query.
 pose proof(m _ terms)as ds;pose proof(m _ grades)as es;cbn[rename_formula]in ds,es.
 unfold Receiver.base in ds,es;rewrite ArithmeticTermTowerBounds.iterate_rename in ds,es.
 apply(use J f m z u stage high formed);apply invoke.
 apply(Receiver.at_prefix J(act f e)(rn f c)(act f v)_ _ _ _ _ z query (fun j bound=>m _ (fit j bound))).
 - exact(prefix_move G J f e v d C n D E m tel).
 - exact ds.
 - exact es.
 - exact low.
 - exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 512 J z)high).
Qed.
Print Assumptions at_port.
Print Assumptions at_prefix.
