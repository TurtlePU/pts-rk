(** Assemble same-bank children with a numerical bound on each proof key,
    separately from the height used for the parent. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank Node Select.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require MeasuredGraft ProductRows.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds
 ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation tree Q R p j:=(fact R(Succ Q)Tree[p;j]).
Definition cell Q R V H m p j:=And(tree Q R p j)(DepthView.below V H p(Succ m)).
Definition template:=cell(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 0)(Var 6).
Definition item z Q R V H m j:=RoundLogic.locals 1 z template[Q;R;V;H;m;j](fun _=>Zero).
Lemma fields Q R V H m j u:RoundLogic.call template(RoundLogic.front 1 u++[Q;R;V;H;m;j])(fun _=>Zero)=cell Q R V H m(u 0)j.
Proof. unfold RoundLogic.call,template,cell;cbn[subst_formula];rewrite fact_subst,ProductRows.below_sub;reflexivity. Qed.
Lemma item_move z Q R V H m j f:rename_formula f(item z Q R V H m j)=
 item(rn f z)(rn f Q)(rn f R)(rn f V)(rn f H)(rn f m)(rn f j).
Proof. unfold item;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G z Q R V H m j p (fit:le G p z)(data:derives G(cell Q R V H m p j)):
 derives G(item z Q R V H m j).
Proof. eapply(RoundLogic.introduce G 1 _ _ _ _ (fun _=>p));[intros;exact fit|rewrite fields;exact data]. Qed.
Lemma read G z Q R V H m j Z (it:derives G(item z Q R V H m j))
 (use:forall J f,mv G J f->forall p,le J p(rn f z)->
  derives J(cell(rn f Q)(rn f R)(rn f V)(rn f H)(rn f m)p(rn f j))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 1 _ _ _ _ _ it);intros J f mf u fit data;cbn[map]in data;rewrite fields in data;
 exact(use J f mf(u 0)(fit 0 ltac:(lia))data). Qed.
Theorem selected G z Q R V H m j c (raw0:derives G(raw Q R))(dim:derives G(Depth.model V H))
 (rz:le G z Q)(dz:le G z V)(paid:le G c m)(old:derives G(Side.saved z j c)):
 derives G(item z Q R V H m j).
Proof. eapply(Select.one _ _ _ _ _ _ _ _ _ raw0 dim rz dz old);intros J f mf p h fit cost tr dep;rewrite item_move.
 apply(put _ _ _ _ _ _ _ _ p fit);apply and_intro;[exact tr|].
 refine(DepthView.put _ _ _ _ _ h _ dep);apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ cost(mf _ paid)). Qed.
Theorem original G z W S Q R V H m j p (src:derives G(raw W S))(dst:derives G(raw Q R))(dim:derives G(Depth.model V H))
 (wz:le G W z)(wq:le G W Q)(dv:le G(Workspace.price W)V)(paid:le G p m)(tr:derives G(tree W S p j)):
 derives G(item z Q R V H m j).
Proof.
 apply(put _ _ _ _ _ _ _ _ p(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tr)wz));apply and_intro.
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wq src dst tr).
 - exact(DepthView.put _ _ _ _ _ p(ArithmeticSuccessorDeductions.successor_monotone _ _ _ paid)
    (Original.from_tree _ _ _ _ _ _ _ src dim dv tr)).
Qed.
Fixpoint cells G Q R V H m ps js:Type:=match ps,js with
 |[],[]=>unit|p::rs,j::ls=>(derives G(cell Q R V H m p j)*cells G Q R V H m rs ls)%type|_,_=>False end.
Fixpoint inputs G z Q R V H m js:Type:=match js with
 |[]=>unit|j::ls=>(derives G(item z Q R V H m j)*inputs G z Q R V H m ls)%type end.
Lemma cells_move G J f Q R V H m (mf:mv G J f):forall ps js,cells G Q R V H m ps js->
 cells J(rn f Q)(rn f R)(rn f V)(rn f H)(rn f m)(map(rn f)ps)(map(rn f)js).
Proof.
 induction ps as [|p ps ih];intros [|j js] old;cbn in old|-*;try contradiction;[exact tt|].
 split;[|exact(ih js(snd old))]. pose proof(mf _ (fst old))as row;unfold cell in row|-*;
 cbn [rename_formula]in row;rewrite fact_rename,DepthView.below_ren in row;exact row.
Qed.
Theorem collect G z Q R V H m:forall js Z,inputs G z Q R V H m js->
 (forall J f,mv G J f->forall ps,length ps=length js->
  (forall i p,nth_error ps i=Some p->le J p(rn f z))->
  cells J(rn f Q)(rn f R)(rn f V)(rn f H)(rn f m)ps(map(rn f)js)->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction js as [|j js ih];intros Z jobs use.
 - assert(idmove:mv G G(fun i=>i))by(intros A pr;rewrite ArithmeticInductionSyntax.rename_identity;exact pr).
   rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use G(fun i=>i) idmove []);
   [reflexivity|intros [|i] p no;discriminate|exact tt].
 - eapply(ih Z(snd jobs));intros J f mf ps len fit rows.
   pose proof(mf _ (fst jobs))as head;rewrite item_move in head.
   eapply(read _ _ _ _ _ _ _ _ _ head);intros I g mg p bound row.
   rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use I _ (Select.join _ _ _ _ _ mf mg)(p::map(rn g)ps)).
   + cbn;rewrite length_map,len;reflexivity.
   + intros [|i] x mem;cbn in mem.
     * injection mem as <-;rewrite <- (ArithmeticEquality.rename_term_comp z g f);exact bound.
     * rewrite nth_error_map in mem;destruct(nth_error ps i)as [q|]eqn:eq0;[|discriminate].
       injection mem as <-;rewrite <- (ArithmeticEquality.rename_term_comp z g f);exact(mg _ (fit i q eq0)).
   + cbn;split;[rewrite !ArithmeticEquality.rename_term_comp in row;exact row|].
     pose(proof:=cells_move _ _ _ _ _ _ _ _ mg ps _ rows).
     rewrite map_map in proof;rewrite !ArithmeticEquality.rename_term_comp in proof.
     replace (map (fun x=>rn g(rn f x)) js) with (map(rn(fun i=>g(f i)))js) in proof by
       (apply map_ext;intro x;symmetry;apply ArithmeticEquality.rename_term_comp).
     exact proof.
Qed.
Lemma written G Q R V H m:forall ps js,cells G Q R V H m ps js->MeasuredGraft.written G Q R ps js.
Proof. induction ps as [|p ps ih];intros [|j js] data;try contradiction;[exact tt|exact(and_left _ _ _(fst data),ih js(snd data))]. Qed.
Lemma heights G Q R V H m:forall ps js,cells G Q R V H m ps js->forall i p,nth_error ps i=Some p->derives G(DepthView.below V H p(Succ m)).
Proof. induction ps as [|p ps ih];intros [|j js] data [|i] x eq0;try contradiction;try discriminate;
 [injection eq0 as <-;exact(and_right _ _ _(fst data))|exact(ih js(snd data)i x eq0)]. Qed.
Print Assumptions collect.
