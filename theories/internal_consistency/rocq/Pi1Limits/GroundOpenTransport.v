(** Price a fixed source derivation under an open PTS binder. Each free
    arithmetic variable is supplied together with its actual Good proof. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Morphisms RedexRanks AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRFunctionalFormulaLogic.
From Pi1Limits Require Import GroundDegree GroundDegreeContext GroundDegreeSearch GroundDegreeMarks
 GroundDegreeNormal GroundProofArguments GroundProofSequent.
Import DirectRKernel.Core Structural NegativeLogic Codes FirstOrder ListNotations.
Unset Implicit Arguments.

Definition apply_live {n} (G:Ctx nat n) f u T d
 (wfG:@wf nat RankSorts n G) (typed:Typed G (app f u) T)
 (fn:callee G f d)(arg:live G u d) : callee G (app f u) d.
Proof.
 destruct(app_inversion RankSorts _ _ _ typed)as[A[B[ft rest]]].
 destruct(typing_type_rank _ _ _ wfG ft)as[s hs].
 split;[intros r hr;eapply Nat.le_trans;[exact(application_rank_le_function G f u r s wfG hr hs)|exact(proj1 fn _ hs)]|].
 exact(conj(proj1 fn)(conj(proj2 fn)arg)).
Qed.

Fixpoint feed_all {n} (f:Term nat n) k : (Fin k->Term nat n)->(Fin k->Term nat n)->Term nat n :=
 match k with
 |0=>fun _ _=>f
 |S j=>fun v g=>app(app(feed_all f j (fun i=>v(fsucc i)) (fun i=>g(fsucc i)))(v fzero))(g fzero)
 end.
Fixpoint argument_cost {n} k : (Fin k->Term nat n)->(Fin k->Term nat n)->nat :=
 match k with 0=>fun _ _=>0 | S j=>fun v g=>
 argument_cost j (fun i=>v(fsucc i))(fun i=>g(fsucc i))+nodes(v fzero)+nodes(g fzero)+2 end.
Lemma feed_size {n} (f:Term nat n) k v g:nodes(feed_all f k v g)=nodes f+argument_cost k v g.
Proof. revert v g;induction k;intros;cbn [feed_all argument_cost nodes];[lia|rewrite IHk;lia]. Qed.

Lemma feed k (p:formula k):forall n (G:Ctx nat n) f v g d,
 @wf nat RankSorts n G -> Typed G f(translate_formula(quantify k p)vacant)->callee G f d->
 (forall i, Typed G (v i)(lift_closed Domain) /\ live G (v i)d) ->
 (forall i, Typed G (g i)(GoodAt(v i)) /\ live G (g i)d) ->
 Typed G(feed_all f k v g)(translate_formula p v) /\ callee G(feed_all f k v g)d.
Proof.
 revert p;induction k;intros p n G f v g d wfG typed root digits guards.
 - replace (translate_formula p v) with (@translate_formula 0 p n vacant);
   [exact(conj typed root)|apply FunctionalTranslation.formula_ext;intro i;inversion i].
 - destruct(IHk (universal p) n G f (fun i=>v(fsucc i)) (fun i=>g(fsucc i)) d wfG typed root
   (fun i=>digits(fsucc i))(fun i=>guards(fsucc i)))as[prev prior].
   set (fn:=feed_all f k (fun i=>v(fsucc i))(fun i=>g(fsucc i))) in *.
   set (rest:=fun i=>v(fsucc i)) in *.
   pose proof(tApp prev (proj1(digits fzero)))as part.
   change (Typed G (app fn(v fzero)) (subst(Arrow(GoodAt V0)(translate_formula p(extend rest)))(v fzero))) in part.
   rewrite subst_arrow,FunctionalFormulaLogic.formula_instance in part.
   assert (mid:callee G(app fn(v fzero)) d) by (eapply apply_live;[exact wfG|exact part|exact prior|exact(proj2(digits fzero))]).
   pose proof(arrow_application G _ _ _ _ part (proj1(guards fzero)))as full.
   replace (translate_formula p v) with (translate_formula p(fin_match (v fzero) rest)).
   + split;[exact full|exact(apply_live G _ _ _ d wfG full mid (proj2(guards fzero)))].
   + apply FunctionalTranslation.formula_ext;intro i;dependent elimination i;reflexivity.
Qed.

Definition term_at {n} k ctx (p:formula k)(pr:FunctionalSyntax.derives ctx p)
 v g (args:list(Term nat n)):=fold_left (@app nat n) args
 (feed_all(lift_closed(operator k ctx p pr)) k v g).

Theorem price {n} k ctx (p:formula k) pr (G:Ctx nat n) v g args d
 (target:@wf nat RankSorts n G)(room:limit k ctx p pr<=d)
 (digits:forall i,Typed G (v i)(lift_closed Domain) /\ live G(v i)d)
 (guards:forall i,Typed G (g i)(GoodAt(v i)) /\ live G(g i)d)
 (ports:Forall2(fun P a=>Typed G a (translate_formula P v) /\ live G a d)ctx args):
 let t:=term_at k ctx p pr v g args in
 Typed G t (translate_formula p v) /\ live G t d /\
 nodes t=nodes(operator k ctx p pr)+argument_cost k v g+cost args.
Proof.
 set(op:=operator k ctx p pr). pose proof(operator_typed k ctx p pr)as src.
 fold op in src. pose proof(lift_closed_typed G _ _ src)as start.
 rewrite GroundDegreeDiagram.lifted_formula in start.
 replace (translate_formula(quantify k(curried ctx p))(fun i=>lift_closed(vacant i))) with
 (@translate_formula 0 (quantify k(curried ctx p)) n vacant) in start by
 (apply FunctionalTranslation.formula_ext;intro i;inversion i).
 destruct(fixed_bound _ _ src) as[r safe].
 assert (cap:conservativeRank op<=d) by (unfold limit in room;unfold op;lia).
 assert (base:callee G(lift_closed op)d).
 { split.
   - intros i hi; eapply Nat.le_trans;[|exact cap].
     eapply (move_ranks ε G (fun i:Fin 0=>match i with end) op _ _ wf_empty target);[intro empty;inversion empty|exact src|exact r|exact hi].
   - apply inside_live. eapply relax;[exact cap|]. eapply lifted;eassumption. }
 destruct(feed k(curried ctx p)n G _ v g d target start base digits guards)as[h bound].
 destruct(consume G p v d ctx args ports target _ h bound)as[result [_ fee]].
 split;[exact result|]. split;[exact fee|]. unfold term_at;rewrite cost_exact,feed_size.
 unfold lift_closed;rewrite nodes_rename;reflexivity.
Qed.
Print Assumptions feed.
Print Assumptions price.
