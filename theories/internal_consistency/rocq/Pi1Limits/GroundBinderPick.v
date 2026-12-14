(** A single in-range witness suffices for a bounded existential, and a
    single counterexample suffices for the negation of a bounded universal.
    Both numeral arguments specialize one fixed open derivation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax
 DirectRFunctionalTranslation DirectRCodes DirectRProofs.
From UniformLogic Require Branch.
From Robinson Require FiniteFold.
From Pi1Limits Require Import GroundDegreeShape GroundOpenCode GroundBinderMatrix
 GroundBinderLiteral GroundProofArguments GroundProofSequent.
From Pi1Limits Require GroundDegreeArithmetic GroundDegreeBoundedRank GroundDegreeBoundedSizeLeaves.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Definition conclusion {k} (p:formula(S k)) sign b :=
 if sign:bool then existential(conjunction(range b)p) else neg(universal(implication(range b)p)).

Lemma bridge {k} (p:formula(S k)) sign b N :
 derives [equal(trename fsucc b)(trename fsucc N);range N;signed sign p]
         (frename fsucc (conclusion p sign b)).
Proof.
 assert(inside:forall G, In (equal(trename fsucc b)(trename fsucc N)) G ->
       In (range N) G -> derives G (range b)).
 { intros G eq le; apply (redirect G N b);[apply FiniteFold.eq_sym_rule,hypothesis,eq|apply hypothesis,le]. }
 destruct sign.
 - change (derives [equal(trename fsucc b)(trename fsucc N);range N;p] (existential (frename (weak fsucc)(conjunction(range b)p)))).
   eapply existential_intro with (t:=variable fzero); rewrite Branch.open_fresh.
   apply conjunction_intro;[apply inside|apply hypothesis];cbn;auto.
 - apply implication_intro. apply implication_elim with(A:=p);[apply hypothesis;cbn;auto|].
   eapply implication_elim with (A:=range b);[apply fresh|apply inside];cbn;auto.
Qed.

Lemma raise_conclusion {k} (p:formula(S k)) sign b :
 conclusion(raised p) sign (trename fsucc b)=frename fsucc(conclusion p sign b).
Proof. destruct sign;unfold conclusion,neg;cbn [frename];now rewrite range_shift. Qed.

Definition deduction {k} p sign (b:FirstOrder.term k) :=
 bridge (raised p) sign (trename fsucc b) (variable fzero).
Definition program {k} p sign (b:FirstOrder.term k) := operator _ _ _ (deduction p sign b).
Definition output {k} p sign (b:FirstOrder.term k) v N i eqp row :=
 app(app(app(run(program p sign b)(S(S k))(values i (values N v)))eqp)
            (Kernel.ground_order_proof i N))row.

Lemma instance {k} (p:formula(S k)) sign i N v :
 translate_formula(signed sign(raised p))(@digits 0 (S(S k))(values i (values N v))) =
 translate_formula(signed sign p)(fin_match (@lift_closed 0 (Codes.numeral i))(digits v)).
Proof.
 rewrite signed_raise,FunctionalTranslation.formula_source_rename.
 apply FunctionalTranslation.formula_ext;intro j;dependent elimination j;reflexivity.
Qed.

Definition operator_bound {k} p sign (b:FirstOrder.term k) :=
 Nat.max 14 (Nat.max constants (stamp(program p sign b))).
Definition node_bound {k} p sign (b:FirstOrder.term k) N bound (eqp row:Term nat 0) :=
 nodes(program p sign b)+S(S k)*(3*coefficient*(S bound)^2+2)+nodes eqp+
 S N*GroundDegreeBoundedSizeLeaves.frame bound+nodes row+3.

Theorem construct {k} (p:formula(S k)) sign b v N i row eqp c bound
 (room:operator_bound p sign b<=c)(inside:i<=N)(cutoff:N<=bound)(parameters:forall j,v j<=bound)
 (eval:Typed ε eqp(EqAt(translate_term(digits v)b)(lift_closed(Codes.numeral N))))
 (eqcap:stamp eqp<=c)
 (picked:Typed ε row(translate_formula(signed sign p)
                    (fin_match(@lift_closed 0 (Codes.numeral i))(digits v))))
 (rowcap:stamp row<=c):
 let t:=output p sign b v N i eqp row in
 Typed ε t(translate_formula(conclusion p sign b)(digits v)) /\
 nodes t<=node_bound p sign b N bound eqp row /\ stamp t<=c.
Proof.
 pose proof(operator_typed _ _ _ (deduction p sign b)) as ot;fold(program p sign b)in ot.
 pose proof(run_typed _ _ _ ε _ (values i (values N v)) ot) as fn.
 set (env:=@digits 0 (S(S k))(values i(values N v))) in *.
 change (Typed ε (run(program p sign b)(S(S k))(values i(values N v)))
  (Arrow (EqAt(translate_term env (trename fsucc(trename fsucc b)))(lift_closed(Codes.numeral N)))
    (Arrow(LeAt(lift_closed(Codes.numeral i))(lift_closed(Codes.numeral N)))
      (Arrow(translate_formula(signed sign(raised p))env)
            (translate_formula(frename fsucc(conclusion(raised p)sign(trename fsucc b)))env))))) in fn.
 unfold env in fn;rewrite raise_conclusion,!FunctionalTranslation.term_source_rename,
   instance,!FunctionalTranslation.formula_source_rename in fn.
 pose proof(Kernel.ground_order_typed i N inside) as ground.
 unfold output;split.
 - eapply arrow_application;[eapply arrow_application;[eapply arrow_application;[exact fn|exact eval]|]|exact picked].
   now rewrite !lift_closed_zero.
 - assert(fit:forall j, values i(values N v)j<=bound).
   { intro j;dependent elimination j as[fzero|fsucc j];[exact(Nat.le_trans _ _ _ inside cutoff)|].
     dependent elimination j;[exact cutoff|apply parameters]. }
   pose proof(run_size(program p sign b)(S(S k))(values i(values N v))bound fit).
   pose proof(GroundDegreeBoundedSizeLeaves.order_bound i N bound (Nat.le_trans _ _ _ inside cutoff) cutoff).
   unfold operator_bound in room.
   pose proof(run_stamp(S(S k))(program p sign b)(values i(values N v))c ltac:(lia) ltac:(lia)).
   pose proof(GroundDegreeBoundedRank.arithmetic _ (GroundDegreeArithmetic.order_tree i N)).
   split;[unfold node_bound;cbn [nodes];lia|cbn [stamp];lia].
Qed.
Print Assumptions bridge.
Print Assumptions construct.
