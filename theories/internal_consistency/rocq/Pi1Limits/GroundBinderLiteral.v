(** Recover the bounded universal or negated bounded existential at the
    original upper expression. The numerical cutoff is an argument of a
    fixed logical derivation, so increasing it never changes the derivation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRCodes.
From UniformLogic Require Branch.
From Pi1Limits Require Import GroundDegreeShape GroundDegreeMarks GroundOpenCode GroundBinderMatrix
 GroundBinderClosed GroundProofArguments GroundProofSequent GroundOpenTransport.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition range {k}(b:FirstOrder.term k):=less_equal(variable fzero)(trename fsucc b).
Definition premise {k}(p:formula(S k)) sign b:=
 universal(implication(range b)(neg(signed(negb sign)p))).
Definition conclusion {k}(p:formula(S k)) sign b:=
 if sign:bool then universal(implication(range b)p) else neg(existential(conjunction(range b)p)).

Lemma fresh {k}(a:formula(S k)) G (member:In(frename fsucc(universal a)) G):derives G a.
Proof.
 pose proof(universal_elim _ G (frename(weak fsucc)a)(variable fzero)(hypothesis _ G _ member))as h.
 now rewrite Branch.open_fresh in h.
Qed.
Lemma redirect {k} G (b N:FirstOrder.term k)
 (eqv:derives G (equal(trename fsucc b)(trename fsucc N))) (src:derives G(range b)):derives G(range N).
Proof.
 exact(equality_replace _ _ (less_equal(variable(fsucc fzero))(variable fzero)) _ _ eqv src).
Qed.

Lemma bridge {k} (p:formula(S k)) sign b N:
 derives [equal b N;premise p sign N] (conclusion p sign b).
Proof.
 destruct sign;cbn [conclusion negb signed].
 - apply universal_intro,implication_intro,classical.
   eapply implication_elim with(A:=range N);[apply fresh;cbn;auto|].
   eapply redirect;apply hypothesis;cbn;auto.
 - apply implication_intro.
   eapply existential_elim with(A:=conjunction(range b)p);[apply hypothesis;now left|].

   assert(port:derives (conjunction(range b)p::map(frename fsucc)
     [existential(conjunction(range b)p);equal b N;premise p false N]) (conjunction(range b)p))
     by (apply hypothesis;now left).
   apply implication_elim with(A:=p);[|exact(conjunction_right _ _ _ _ port)].
   eapply implication_elim with(A:=range N);[apply fresh;cbn;auto|].
   eapply redirect;[apply hypothesis;cbn;auto|exact(conjunction_left _ _ _ _ port)].
Qed.
Definition raised {k}(p:formula(S k)):=frename(weak (@fsucc k))p.
Definition values {k}(N:nat)(v:Fin k->nat):Fin(S k)->nat:=fin_match N v.
Lemma signed_raise {k} b (p:formula(S k)):
 signed b(raised p)=frename(weak fsucc)(signed b p).
Proof. now destruct b. Qed.
Lemma decode {k} (p:formula(S k)) sign N v:
 translate_formula(premise(raised p)sign(variable fzero))(@digits 0 (S k)(values N v))
 = matrix_goal p sign v N.
Proof.
 unfold premise,range,matrix_goal;cbn [translate_formula trename translate_term neg].
 rewrite lift_closed_zero. f_equal;f_equal;f_equal.
 - unfold range_at,extend,values,digits;cbn [fin_match]. now rewrite <-lift_closed_shift.
 - unfold sign_at,Neg;f_equal;rewrite signed_raise,FunctionalTranslation.formula_source_rename.
   apply FunctionalTranslation.formula_ext;intro j;dependent elimination j as[fzero|fsucc j];
    [reflexivity|]. unfold extend,digits,values;cbn [weak fin_match];now rewrite <-lift_closed_shift.
Qed.
Print Assumptions bridge.
Print Assumptions decode.

Lemma range_shift {k} (b:FirstOrder.term k):
 range(trename fsucc b)=frename(weak fsucc)(range b).
Proof.
 assert(comm:forall n m (r:Fin n->Fin m)(t:FirstOrder.term n), trename(weak r)(trename fsucc t)=trename fsucc(trename r t)).
 { intros n m r t;induction t;cbn;congruence. }
 unfold range;cbn [frename trename];rewrite comm;reflexivity.
Qed.
Lemma raised_result {k} (p:formula(S k)) sign b:
 conclusion(raised p) sign(trename fsucc b)=frename fsucc(conclusion p sign b).
Proof. destruct sign;unfold conclusion,neg;cbn [frename];now rewrite range_shift. Qed.

Definition deduction {k} p sign (b:FirstOrder.term k):=
 bridge(raised p)sign(trename fsucc b)(variable fzero).
Definition program {k} p sign (b:FirstOrder.term k):=operator _ _ _ (deduction p sign b).
Definition output {k} p sign (b:FirstOrder.term k) v N eqp rows:=
 app(app(run(program p sign b)(S k)(values N v))eqp)(GroundBinderClosed.term p sign v N rows).
Lemma run_stamp {n} k (f:Term nat n) v c:
 stamp f<=c -> constants<=c -> stamp(run f k v)<=c.
Proof.
 revert v;induction k;intros v small room;[exact small|].
 cbn [run];unfold GroundDegreeDiagram.feed,lift_closed;cbn [stamp];rewrite !stamp_rename.
 pose proof(IHk (fun i=>v(fsucc i)) small room);pose proof(numbers(v fzero));lia.
Qed.
Definition operator_bound {k} p sign (b:FirstOrder.term k):=
 Nat.max(branches p sign)(stamp(program p sign b)).
Definition node_bound {k} p sign (b:FirstOrder.term k) v N bound limit (eqp:Term nat 0):=
 nodes(program p sign b)+S k*(3*coefficient*(S bound)^2+2)+nodes eqp+2+
 bytes_bound p sign v N limit.

Theorem construct {k} (p:formula(S k)) sign b v N row eqp c bound limit
 (room:operator_bound p sign b<=c)(cutoff:N<=bound)(parameters:forall i,v i<=bound)
 (eval:Typed ε eqp(EqAt(translate_term(digits v)b)(lift_closed(Codes.numeral N))))
 (eqcap:stamp eqp<=c)
 (rows:forall i,i<=N-> Typed ε (row i)(translate_formula(signed sign p)
  (fin_match(@lift_closed 0 (Codes.numeral i))(digits v))) /\
  stamp(row i)<=c /\ nodes(row i)<=limit):
 let t:=output p sign b v N eqp row in
 Typed ε t(translate_formula(conclusion p sign b)(digits v)) /\
 nodes t<=node_bound p sign b v N bound limit eqp /\ stamp t<=S c.
Proof.
 unfold operator_bound in room.
 destruct(GroundBinderClosed.construct p sign v N row c limit ltac:(lia) rows)as[closed [size cap]].
 pose proof(operator_typed _ _ _ (deduction p sign b))as ot;fold(program p sign b)in ot.
 pose proof(run_typed _ _ _ ε _ (values N v) ot)as appfn.
 change(Typed ε (run(program p sign b)(S k)(values N v))
  (Arrow (EqAt(translate_term (digits(values N v))(trename fsucc b))(lift_closed(Codes.numeral N)))
   (Arrow(translate_formula(premise(raised p)sign(variable fzero))(digits(values N v)))
    (translate_formula(conclusion(raised p)sign(trename fsucc b))(digits(values N v))))))in appfn.
 rewrite FunctionalTranslation.term_source_rename,decode,raised_result,FunctionalTranslation.formula_source_rename in appfn.
 unfold output;split.
 - eapply arrow_application;[eapply arrow_application;[exact appfn|exact eval]|exact closed].
 - split.
   + assert(small:forall j,values N v j<=bound)by(intro j;dependent elimination j;[exact cutoff|apply parameters]).
     pose proof(run_size(program p sign b)(S k)(values N v)bound small).
     unfold node_bound;cbn [nodes];lia.
   + assert(fee:constants<=c)by(unfold branches in room;lia).
     pose proof(run_stamp(S k)(program p sign b)(values N v)c ltac:(lia) fee).
     cbn [stamp];lia.
Qed.
Print Assumptions construct.
