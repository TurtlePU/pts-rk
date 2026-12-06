(** Decide a signed atom at any numeral environment. The two evaluation
    equalities feed a sequent compiled before the environment is chosen. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalSyntax DirectRFunctionalTranslation DirectRProofs.
From Robinson Require FiniteFold.
From Pi1Limits Require Import GroundDegreeShape GroundProofArguments GroundProofSequent
 GroundOpenCode GroundBinderMatrix GroundBinderLiteral.
From Pi1Limits Require GroundProofAtoms GroundBinderValue GroundBinderEstimate
 GroundDegreeArithmetic GroundProofOriginalOrder GroundDegreeObservation
 GroundDegreeObserverRank GroundDegreeChallenge GroundDegreeCounter.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder FunctionalSyntax.
Unset Implicit Arguments.

Local Abbreviation atom := GroundProofAtoms.atom.
Local Abbreviation verdict := GroundProofAtoms.verdict.
Local Abbreviation value := GroundProofAtoms.value.
Definition target order bit (x y:Term nat 0) :=
 let p := if order:bool then Codes.LeAt x y else Codes.EqAt x y in
 if bit:bool then p else Codes.Neg p.

Lemma translate {k} order bit (x y:FirstOrder.term k) env:
 translate_formula (signed bit (atom order x y)) env =
 target order bit (translate_term env x)(translate_term env y).
Proof. now destruct order,bit. Qed.

Definition reflexive i := GroundBinderValue.witness (fun _:Fin 1=>i) (variable fzero).
Definition comparison order i j :=
 if order:bool then if i<=?j then Kernel.ground_order_proof i j else GroundProofOriginalOrder.term i j
 else if i=?j then reflexive i else GroundDegreeObservation.neq i j.
Definition comparison_bound := Nat.max 15 GroundBinderEstimate.bound.

Lemma compared order i j:
 Typed ε (comparison order i j)(target order (verdict order i j)(Codes.numeral i)(Codes.numeral j)) /\
 stamp(comparison order i j)<=comparison_bound.
Proof.
 destruct order;unfold verdict,comparison;
 [destruct (i<=?j) eqn:E|destruct (i=?j) eqn:E];cbn [target];split.
 - apply Kernel.ground_order_typed,Nat.leb_le,E.
 - apply (Nat.le_trans _ GroundBinderEstimate.bound);
   [apply GroundBinderEstimate.stamp_tree,GroundBinderEstimate.widen,GroundDegreeArithmetic.order_tree|apply Nat.le_max_r].
 - apply GroundProofOriginalOrder.typed,Nat.leb_gt,E.
 - eapply Nat.le_trans;[apply GroundProofOriginalOrder.rank|apply Nat.le_max_l].
 - apply Nat.eqb_eq in E;subst j;exact (GroundBinderValue.typed (fun _:Fin 1=>i)(variable fzero)).
 - apply (Nat.le_trans _ GroundBinderEstimate.bound);[apply GroundBinderEstimate.stamp_tree;
   exact(proj2(proj2(GroundBinderEstimate.tree (fun _:Fin 1=>i)(variable fzero))))|apply Nat.le_max_r].
 - unfold GroundDegreeObservation.neq;rewrite GroundDegreeChallenge.same.
   apply GroundDegreeCounter.equality_typed,Nat.eqb_neq,E.
 - eapply Nat.le_trans;[apply GroundDegreeObserverRank.upper_eq|apply Nat.le_max_l].
Qed.

Definition ports {k} order bit (x y N M:FirstOrder.term k) :=
 [equal x N;equal y M;signed bit(atom order N M)].
Lemma bridge {k} order bit (x y N M:FirstOrder.term k):
 derives (ports order bit x y N M)(signed bit(atom order x y)).
Proof.
 set(G:=ports order bit x y N M).
 assert(left:derives G(equal N x)) by (apply FiniteFold.eq_sym_rule,hypothesis;now left).
 assert(right:derives G(equal M y)) by (apply FiniteFold.eq_sym_rule,hypothesis;right;now left).
 assert(head:derives G(signed bit(atom order N M))) by (apply hypothesis;right;right;now left).
 set(A:=signed bit(atom order(variable fzero)(trename fsucc M))).
 set(B:=signed bit(atom order(trename fsucc x)(variable fzero))).
 assert(a:forall t,instantiate A t=signed bit(atom order t M)).
 { intro t;destruct bit,order;unfold A,instantiate,signed,atom,neg;
   cbn [fsubst tsubst fin_match];now rewrite FiniteFold.instance_shift_term. }
 assert(b:forall t,instantiate B t=signed bit(atom order x t)).
 { intro t;destruct bit,order;unfold B,instantiate,signed,atom,neg;
   cbn [fsubst tsubst fin_match];now rewrite FiniteFold.instance_shift_term. }
 rewrite <-b;apply (equality_replace _ _ B M y right);rewrite b,<-a.
 apply (equality_replace _ _ A N x left);now rewrite a.
Defined.

Definition raised {k}(t:FirstOrder.term k) := trename (fun i=>fsucc(fsucc i)) t.
Definition values {k} i j (v:Fin k->nat):Fin(S(S k))->nat := fin_match i(fin_match j v).
Definition op {k} order bit (x y:FirstOrder.term k) :=
 operator _ _ _ (bridge order bit (raised x)(raised y)(variable fzero)(variable(fsucc fzero))).
Definition term {k} order (x y:FirstOrder.term k) v :=
 let i:=value v x in let j:=value v y in
 app(app(app(run(op order (verdict order i j) x y)(S(S k))(values i j v))
  (GroundBinderValue.witness v x))(GroundBinderValue.witness v y))(comparison order i j).
Definition ceiling {k} (x y:FirstOrder.term k) :=
 Nat.max constants (Nat.max comparison_bound
 (Nat.max (Nat.max(stamp(op true true x y))(stamp(op true false x y)))
          (Nat.max(stamp(op false true x y))(stamp(op false false x y))))).
Lemma op_bound {k} order bit (x y:FirstOrder.term k):stamp(op order bit x y)<=ceiling x y.
Proof. unfold ceiling;destruct order,bit;lia. Qed.

Theorem construct {k} order (x y:FirstOrder.term k) v:
 let t:=term order x y v in
 Typed ε t(translate_formula(signed(verdict order (value v x)(value v y))(atom order x y))(digits v)) /\
 stamp t<=ceiling x y.
Proof.
 set(i:=value v x);set(j:=value v y);set(bit:=verdict order i j).
 set(env:=values i j v).
 pose proof(operator_typed _ _ _ (bridge order bit (raised x)(raised y)
   (variable fzero)(variable(fsucc fzero))))as ht;fold(op order bit x y)in ht.
 pose proof(run_typed _ _ _ ε _ env ht)as call.
 set(d:=@digits 0 _ env).
 change (Typed ε (run(op order bit x y)(S(S k))env)
  (Arrow (Codes.EqAt(translate_term d(raised x))(d fzero))
   (Arrow (Codes.EqAt(translate_term d(raised y))(d(fsucc fzero)))
    (Arrow(translate_formula(signed bit(atom order(variable fzero)(variable(fsucc fzero))))d)
          (translate_formula(signed bit(atom order(raised x)(raised y)))d)))))in call.
 assert(evals:forall s,translate_term d(raised s)=GroundBinderValue.raw v s).
 { intro s;unfold raised;rewrite FunctionalTranslation.term_source_rename.
   apply GroundBinderValue.represented. }
 assert(n0:d fzero=Codes.numeral i)by apply lift_closed_zero.
 assert(n1:d(fsucc fzero)=Codes.numeral j)by apply lift_closed_zero.
 rewrite !translate in call;cbn [translate_term] in call;rewrite !evals,n0,n1 in call.
 destruct(compared order i j)as[cmp cmp_bound];fold bit in cmp.
 unfold term;fold i j bit env;split.
 - rewrite translate,!GroundBinderValue.represented.
   eapply arrow_application;[eapply arrow_application;[eapply arrow_application;
    [exact call|apply GroundBinderValue.typed]|apply GroundBinderValue.typed]|exact cmp].
 - set(c:=ceiling x y).
   assert(fee:constants<=c)by apply Nat.le_max_l.
   assert(base:comparison_bound<=c)by(unfold c,ceiling;lia).
   pose proof(run_stamp (S(S k))(op order bit x y)env c (op_bound order bit x y)fee).
   pose proof(GroundBinderEstimate.stamp_tree _ (proj2(proj2(GroundBinderEstimate.tree v x)))).
   pose proof(GroundBinderEstimate.stamp_tree _ (proj2(proj2(GroundBinderEstimate.tree v y)))).
   change (Nat.max (Nat.max (Nat.max (stamp(run(op order bit x y)(S(S k))env))
       (stamp(GroundBinderValue.witness v x))) (stamp(GroundBinderValue.witness v y)))
       (stamp(comparison order i j)) <= c).
   assert(lib:GroundBinderEstimate.bound<=c)
    by exact(Nat.le_trans _ _ _ (Nat.le_max_r 15 GroundBinderEstimate.bound)base).
   apply Nat.max_lub;[apply Nat.max_lub;[apply Nat.max_lub;[assumption|lia]|lia]
    |exact(Nat.le_trans _ _ _ cmp_bound base)].
Qed.
Print Assumptions construct.
