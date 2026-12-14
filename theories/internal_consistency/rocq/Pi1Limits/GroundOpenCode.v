(** Encoded cost of the same open bounded split. Track annotations inside
    products and domains as well as the active ranks of the proof. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals RedexRanks SortBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels PassMachine.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFoundations.
From Pi1Limits Require Import GroundDegree GroundDegreeMarks GroundDegreeNormal GroundDegreeCases GroundDegreeShape
 GroundDegreeWireSize GroundOpenTransport GroundOpenCases GroundOpenRange GroundProofSequent.
From Pi1Limits Require GroundDegreeBoundedRealizer GroundDegreeBoundedRank.
Import DirectRKernel.Core Structural Codes Foundations FirstOrder ListNotations RankEstimate.
Unset Implicit Arguments.

Definition constants:=Nat.max(stamp Codes.zero)(Nat.max(stamp Codes.successor)
 (Nat.max(stamp good_zero_proof)(stamp good_succ_proof))).
Lemma numbers i:stamp(Codes.numeral i)<=constants /\ stamp(admitted_numeral i)<=constants.
Proof. induction i as[|i [x g]];unfold constants in *;cbn [Codes.numeral admitted_numeral apps fold_left stamp];lia. Qed.
Lemma apps_bound {n} (args:list(Term nat n)) c (paid:Forall(fun a=>stamp a<=c)args):
 forall f,stamp f<=c->stamp(fold_left (@app nat n)args f)<=c.
Proof. induction paid;intros;cbn [fold_left];[assumption|apply IHpaid;cbn [stamp];lia]. Qed.
Lemma feed_bound {n} k (f:Term nat n) v g c (cap:stamp f<=c):
 (forall i,stamp(v i)<=c)->(forall i,stamp(g i)<=c)->stamp(feed_all f k v g)<=c.
Proof.
 revert v g;induction k;intros v g vs gs;[exact cap|].
 cbn [feed_all stamp];pose proof(IHk _ _ (fun i=>vs(fsucc i))(fun i=>gs(fsucc i)));apply Nat.max_lub;[apply Nat.max_lub;[assumption|apply vs]|apply gs].
Qed.
Definition fixed {k} (P:formula(S(S(S k)))) mode :=
 Nat.max 22(Nat.max constants(stamp(operator _ _ _ (conflict P mode)))).
Definition term {k n} (P:formula(S(S(S k)))) mode N (x g h:Term nat n) env ge actual :=
 fold_left (@app nat n)
  (map(fun i=>handler P mode x env i(witnesses g ge i)(actual i))(seq 0(S N))) (split_head N x g h).

Theorem root {k n} (P:formula(S(S(S k)))) mode N (x g h:Term nat n) env ge actual c
 (static:fixed P mode<=c)(tx:stamp x<=c)(tg:stamp g<=c)(th:stamp h<=c)
 (ve:forall j,stamp(env j)<=c)(vg:forall j,stamp(ge j)<=c)
 (rows:forall i,i<=N->Forall(fun a=>stamp a<=c)(actual i)):
 stamp(term P mode N x g h env ge actual)<=c.
Proof.
 unfold fixed in static;unfold term. apply apps_bound.
 - apply Forall_map,Forall_forall;intros i mem;apply in_seq in mem;unfold handler,term_at.
   apply apps_bound;[apply rows;lia|]. apply feed_bound.
   + unfold lift_closed;rewrite stamp_rename;lia.
   + intro j;dependent elimination j as[fzero|fsucc j].
     * change(stamp(@lift_closed n (Codes.numeral i))<=c);unfold lift_closed;rewrite stamp_rename;pose proof(numbers i);lia.
     * dependent elimination j as[fzero|fsucc j];[exact tx|apply ve].
   + intro j;dependent elimination j as[fzero|fsucc j].
     * change(stamp(@lift_closed n (admitted_numeral i))<=c);unfold lift_closed;rewrite stamp_rename;pose proof(numbers i);lia.
     * dependent elimination j as[fzero|fsucc j];[exact tg|apply vg].
 - unfold split_head,lift_closed;cbn [stamp];rewrite stamp_rename;pose proof(GroundDegreeBoundedRank.full N);lia.
Qed.
Theorem open_wires {n} (G:Ctx nat n) t T c limit (wfG:@wf nat RankSorts n G)
 (literals:ContextLiterals G c)(form:ContextShape G c)
 (typed:Typed G t T)(static:stamp t<=c)(size:nodes t<=limit):
 exists m,GroundDegreeMarks.labels G t m /\ lambda_max m<=S(c+c) /\
 volume m<=2*weight (S(c+c))(n+limit)*limit.
Proof.
 destruct(bounds t)as[shape literal].
 assert(interior:inside G t(S(c+c)))by(eapply interior_shape;[exact wfG|exact literals|exact form|lia|lia|exact typed]).
 destruct(mark_original _ _ _ wfG typed)as[m lab]. exists m;split;[exact lab|]. split.
 - exact(label_bound _ _ _ lab _ (inside_live _ _ _ interior)).
 - eapply Nat.le_trans;[apply(measured _ _ _ _ lab (S(c+c))(n+limit) interior);lia|].
   now apply Nat.mul_le_mono_l.
Qed.
Print Assumptions root.
Print Assumptions open_wires.

Theorem split_wires {k n} (P:formula(S(S(S k)))) mode N (G:Ctx nat n) x g h env ge actual c row_cost
 (wfG:@wf nat RankSorts n G)(literals:ContextLiterals G c)(form:ContextShape G c)(static:fixed P mode<=c)
 (tx:Typed G x(lift_closed Domain) /\ stamp x<=c)(tg:Typed G g(GoodAt x) /\ stamp g<=c)
 (th:Typed G h(LeAt x(lift_closed(numeral N))) /\ stamp h<=c)
 (ve:forall j,Typed G (env j)(lift_closed Domain) /\ stamp(env j)<=c)
 (vg:forall j,Typed G (ge j)(GoodAt(env j)) /\ stamp(ge j)<=c)
 (branches:forall i,i<=N->Forall2(fun A a=>Typed G a(translate_formula A(valuation x env i))
       /\ stamp a<=c)(ports P mode)(actual i) /\ cost(actual i)<=row_cost):
 let t:=term P mode N x g h env ge actual in let size:=GroundOpenRange.budget P mode N x g h env ge row_cost in
 Typed G t (lift_closed Bottom) /\ nodes t<=size /\ exists m,
 GroundDegreeMarks.labels G t m /\ lambda_max m<=S(c+c) /\ volume m<=2*weight (S(c+c))(n+size)*size.
Proof.
 set(d:=Nat.max(Nat.max 45(limit _ _ _ (conflict P mode)))(S(c+c))).
 assert(use:forall t T, Typed G t T /\ stamp t<=c -> Typed G t T /\ live G t d).
 { intros a A [ty cap];split;[exact ty|]. apply inside_live. apply GroundDegreeContext.relax with(c:=S(c+c));
   [unfold d;lia|]. destruct(bounds a)as[shape literal];eapply interior_shape;[exact wfG|exact literals|exact form|lia|lia|exact ty]. }
 assert(rows:forall i,i<=N->Forall(fun a=>stamp a<=c)(actual i) /\
   Forall2(fun A a=>Typed G a(translate_formula A(valuation x env i)) /\live G a d)(ports P mode)(actual i)).
 { intros i small. destruct(branches i small)as[pr size].
   assert(project:forall asrc ats,Forall2(fun A a=>Typed G a(translate_formula A(valuation x env i)) /\stamp a<=c)asrc ats->
    Forall(fun a=>stamp a<=c)ats /\ Forall2(fun A a=>Typed G a(translate_formula A(valuation x env i)) /\live G a d)asrc ats).
   { intros asrc ats relation;induction relation as[|A a As ts one rest [cap vals]];split;constructor;
     first [exact(proj2 one)|exact cap|exact(use _ _ one)|exact vals]. }
   exact(project _ _ pr). }
 destruct(GroundOpenRange.decision P mode N G x g h env ge actual d row_cost wfG ltac:(unfold d;lia)
   (use _ _ tx)(use _ _ tg)(use _ _ th)(fun j=>use _ _ (ve j))(fun j=>use _ _ (vg j))
   (fun i sm=>conj(proj2(rows i sm))(proj2(branches i sm))))as[typing [paid size]].
 split;[exact typing|]. split;[exact size|].
 apply(open_wires G _ _ c _ wfG literals form typing);[|exact size].
 apply root;auto;try apply tx;try apply tg;try apply th.
 - intro j;apply ve.
 - intro j;apply vg.
 - intros i sm;apply(rows i sm).
Qed.
Print Assumptions split_wires.
