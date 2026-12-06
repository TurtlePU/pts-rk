(** Assemble one arbitrary-length bounded split in the original open context.
    Every branch uses the same fixed transport derivation and its actual row
    proofs at the selected numeral. The source of the alternatives is R4. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds Morphisms RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRFunctionalBounded DirectRFoundations DirectRFunctionalAxioms
 DirectRFunctionalSourceAxioms.
From Pi1Limits Require Import GroundDegree GroundDegreeMarks GroundDegreeNormal GroundDegreeContext
 GroundProofSequent GroundProofArguments GroundOpenTransport GroundOpenCases.
From Pi1Limits Require GroundDegreeBoundedRealizer GroundDegreeBoundedSize GroundDegreeBoundedResult.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes Foundations FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition bound_body N:formula 1:=
 implication(less_equal(variable fzero)(numeral N))
 (flat_disjunction(map(fun i=>equal(variable fzero)(numeral i))(seq 0(S N)))).
Lemma root_type N:translate_formula(universal(bound_body N)) (@vacant 0)=R4 N.
Proof.
 unfold bound_body;cbn [translate_formula translate_term].
 rewrite FunctionalSourceAxioms.formula_bounded,FunctionalSourceAxioms.numeral_translation.
 unfold R4;rewrite lift_closed_zero;reflexivity.
Qed.
Definition split_head {n} N (x g h:Term nat n) :=
 app(app(app(lift_closed(GroundDegreeBoundedRealizer.bounded_term N))x)g)h.
Lemma split_range {n} N (G:Ctx nat n) x g h d (wfG:@wf nat RankSorts n G)(room:45<=d)
 (tx:Typed G x(lift_closed Domain) /\ live G x d)
 (tg:Typed G g(GoodAt x) /\ live G g d)
 (th:Typed G h(LeAt x(lift_closed(Codes.numeral N))) /\ live G h d):
 let f:=split_head N x g h in
 Typed G f(FunctionalAxioms.Bounded N x) /\ live G f d.
Proof.
 pose proof(GroundDegreeBoundedResult.certificate N)as [ty [[r interior] _]].
 set(R:=GroundDegreeBoundedRealizer.bounded_term N)in *.
 rewrite <-root_type in ty.
 pose proof(lift_closed_typed G _ _ ty)as start.
 rewrite GroundDegreeDiagram.lifted_formula in start.
 replace (translate_formula (universal(bound_body N))(fun i=>lift_closed(vacant i))) with
 (@translate_formula 0 (universal(bound_body N)) n vacant) in start by
 (apply FunctionalTranslation.formula_ext;intro i;inversion i).
 assert (base:callee G(lift_closed R)d).
 { split;[intros i hi;eapply Nat.le_trans;[|exact room];
    eapply (move_ranks ε G (fun j:Fin 0=>match j with end) R _ _ wf_empty wfG);
    [intro empty;inversion empty|exact ty|exact r|exact hi]|].
   apply inside_live; eapply relax;[exact room|]. eapply lifted;eassumption. }
 set(v:=fin_match x (@vacant n));set(guard:=fin_match g (@vacant n)).
 assert(digits:forall i, Typed G (v i)(lift_closed Domain) /\ live G(v i)d).
 { intro i;dependent elimination i as[fzero|fsucc j];[exact tx|inversion j]. }
 assert(goods:forall i, Typed G (guard i)(GoodAt(v i)) /\ live G(guard i)d).
 { intro i;dependent elimination i as[fzero|fsucc j];[exact tg|inversion j]. }
 destruct(feed 1 (bound_body N)n G(lift_closed R)v guard d wfG start base digits goods)as[part price].
 unfold bound_body in part;cbn[translate_formula translate_term]in part.
 rewrite FunctionalSourceAxioms.formula_bounded,FunctionalSourceAxioms.numeral_translation in part.
 pose proof(arrow_application G _ _ _ _ part (proj1 th))as all.
 split;[exact all|exact(proj2(apply_live G _ _ _ d wfG all price(proj2 th)))].
Qed.
Print Assumptions split_range.

From Pi1Limits Require GroundDegreeArithmetic.
Definition witnesses {k n} (g:Term nat n)(ge:Fin k->Term nat n)i :=
 fin_match(lift_closed(admitted_numeral i))(fin_match g ge).

Lemma digit {n} (G:Ctx nat n) i d (wfG:@wf nat RankSorts n G)(room:14<=d):
 let a:=@lift_closed n (Codes.numeral i) in let b:=@lift_closed n(admitted_numeral i) in
 (Typed G a(lift_closed Domain) /\ live G a d) /\ (Typed G b(GoodAt a) /\ live G b d).
Proof.
 destruct(GroundDegreeArithmetic.ground_families 0 i)as[[rn num][[rg gd]rest]].
 pose proof(lift_closed_typed G _ _ (Foundations.admitted_numeral_typed i))as t.
 split;split.
 - apply lift_closed_typed,Foundations.numeral_typed.
 - apply inside_live; eapply relax;[exact room|]. apply lifted with(T:=Domain);auto using Foundations.numeral_typed.
 - unfold GoodAt in t. rewrite lift_closed_zero in t; exact t.
 - apply inside_live; eapply relax;[exact room|]. apply lifted with(T:=GoodAt(Codes.numeral i));auto using Foundations.admitted_numeral_typed.
Qed.
Lemma handlers_cost {n} xs (fn:nat->Term nat n) limit :
 (forall i,In i xs->nodes(fn i)<=limit) -> cost(map fn xs)<=length xs*(1+limit).
Proof.
 induction xs as[|i xs ih];intros paid;[reflexivity|].
 specialize(ih (fun j inside=>paid j(or_intror inside))).
 specialize(paid i(or_introl eq_refl));change(S(nodes(fn i)+cost(map fn xs))<=S(length xs)*(1+limit));lia.
Qed.
Definition budget {k n} (P:formula(S(S(S k)))) mode N (x g h:Term nat n)
 (env ge:Fin k->Term nat n) row_cost :=
 let static:=nodes(operator _ _ _ (conflict P mode)) in
 GroundDegreeBoundedSize.budget N+nodes x+nodes g+nodes h+3+
 (S N)*(1+static+argument_cost k env ge+nodes x+nodes g+2
      +3*coefficient*(S N)^2+2+row_cost).

Theorem decision {k n} (P:formula(S(S(S k)))) mode N (G:Ctx nat n) x g h env ge actual d row_cost
 (wfG:@wf nat RankSorts n G)(room:Nat.max 45(limit _ _ _ (conflict P mode))<=d)
 (tx:Typed G x(lift_closed Domain) /\ live G x d)
 (tg:Typed G g(GoodAt x) /\ live G g d)
 (th:Typed G h(LeAt x(lift_closed(Codes.numeral N))) /\ live G h d)
 (ve:forall j,Typed G (env j)(lift_closed Domain) /\ live G(env j)d)
 (vg:forall j,Typed G (ge j)(GoodAt(env j)) /\ live G(ge j)d)
 (branches:forall i,i<=N->Forall2(fun A a=>Typed G a(translate_formula A(valuation x env i))
       /\ live G a d)(ports P mode)(actual i) /\ cost(actual i)<=row_cost):
 let handlers:=map(fun i=>handler P mode x env i (witnesses g ge i)(actual i))(seq 0(S N)) in
 let t:=fold_left (@app nat n) handlers (split_head N x g h) in
 Typed G t (lift_closed Bottom) /\ live G t d /\
 nodes t<=budget P mode N x g h env ge row_cost.
Proof.
 set(fn:=fun i=>handler P mode x env i (witnesses g ge i)(actual i)).
 assert(one:forall i,i<=N -> Typed G(fn i)(Neg(EqAt x(lift_closed(Codes.numeral i)))) /\
 live G(fn i)d /\ nodes(fn i)<=nodes(operator _ _ _ (conflict P mode))+
 argument_cost k env ge+nodes x+nodes g+2+3*coefficient*(S N)^2+2+row_cost).
 { intros i small. destruct(branches _ small)as[pr size]. pose proof(digit G i d wfG ltac:(lia))as[num ad].
   assert(vd:forall j,let u:=valuation x env i j in Typed G u(lift_closed Domain) /\ live G u d).
   { intro j;dependent elimination j as[fzero|fsucc j];[exact num|].
     dependent elimination j as[fzero|fsucc j];[exact tx|apply ve]. }
   assert(gd:forall j,Typed G(witnesses g ge i j)(GoodAt(valuation x env i j)) /\ live G(witnesses g ge i j)d).
   { intro j;dependent elimination j as[fzero|fsucc j];[exact ad|].
     dependent elimination j as[fzero|fsucc j];[exact tg|apply vg]. }
   destruct(GroundOpenCases.one P mode G x env i (witnesses g ge i)(actual i)d wfG ltac:(lia) vd gd pr)
    as[typ [act cost_eq]]. split;[exact typ|]. split;[exact act|].
   unfold fn;rewrite cost_eq. cbn [argument_cost valuation witnesses fin_match].
   pose proof(GroundProofArguments.feed_size x i)as digits_size.
   unfold GroundDegreeDiagram.feed in digits_size;cbn [nodes] in digits_size.
   assert(mult:3*coefficient*(S i)^2<=3*coefficient*(S N)^2)by(apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;lia).
   change (nodes(operator _ _ _ (conflict P mode))+
     (argument_cost k env ge +nodes x+nodes g+2+ nodes(@lift_closed n(Codes.numeral i))+
     nodes(@lift_closed n(admitted_numeral i))+2)+cost(actual i)<=
     nodes(operator _ _ _ (conflict P mode))+argument_cost k env ge+nodes x+nodes g+2+
     3*coefficient*(S N)^2+2+row_cost).
   lia. }
 assert(ports_ok:Forall2(fun A a=>Typed G a(Neg A)/\live G a d)
   (FunctionalAxioms.bounded_atoms N x)(map fn(seq 0(S N)))).
 { unfold FunctionalAxioms.bounded_atoms.
   assert(build:forall xs, (forall i,In i xs->i<=N)->Forall2
    (fun A a=>Typed G a(Neg A)/\live G a d)(map(fun i=>EqAt x(lift_closed(Codes.numeral i)))xs)(map fn xs)).
   { induction xs as[|i xs ih];intros inrange;constructor.
     - destruct(one i (inrange i(or_introl eq_refl)))as[t [v _]];auto.
     - apply ih;intros j h0;apply inrange;now right. }
   apply build;intros i mem;apply in_seq in mem;lia. }
 assert(formed:Forall(fun A=>Typed G A(𝓤 6))(FunctionalAxioms.bounded_atoms N x)).
 { unfold FunctionalAxioms.bounded_atoms;apply Forall_map,Forall_forall;intros i mem.
   apply FunctionalBounded.equality_formation;[exact(proj1 tx)|apply lift_closed_typed,Foundations.numeral_typed]. }
 destruct(split_range N G x g h d wfG ltac:(lia) tx tg th)as [alt active].
 destruct(GroundOpenCases.fold G _ _ d wfG ltac:(lia) formed ports_ok _ alt active)as[ty [act len]].
 split;[exact ty|]. split;[exact act|].
 change(nodes(fold_left (@app nat n)(map fn(seq 0(S N)))(split_head N x g h))<=budget P mode N x g h env ge row_cost).
 rewrite len;unfold budget. pose proof(handlers_cost (seq 0(S N)) fn _
   (fun i mem=>proj2(proj2(one i ltac:(apply in_seq in mem;lia)))))as fee.
 rewrite length_seq in fee. unfold split_head,lift_closed;cbn [nodes];rewrite nodes_rename.
 pose proof(GroundDegreeBoundedSize.bounded_size N);lia.
Qed.
Print Assumptions decision.
