(** Finite executable witnesses for annotated standard reduction. A witness
    stores head-step counts and structural descent, not repeated intermediate
    terms or Rocq proofs. Its evaluation uses the unchanged head evaluator. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes StandardReduction
  PositiveNormalizationSyntaxBounds.

Module StandardReductionPrograms.
Import StandardReduction.StandardReduction
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds.

Inductive Program : Type :=
| SortProgram : nat -> Program
| VariableProgram : nat -> Program
| ProductProgram : nat -> Program -> Program -> Program
| LambdaProgram : nat -> Program -> Program -> Program
| ApplicationProgram : nat -> Program -> Program -> Program.

Fixpoint head_run k {n} (t : Term nat n) : option (Term nat n) :=
  match k with 0=>Some t | S j=>match RkEval.head_step t with
    Some u=>head_run j u | None=>None end end.

Fixpoint execute p {n} (t : Term nat n) : option (Term nat n) :=
  match p with
  | SortProgram k=>match head_run k t with Some (𝓤 i)=>Some (𝓤 i)|_=>None end
  | VariableProgram k=>match head_run k t with Some (var i)=>Some (var i)|_=>None end
  | ProductProgram k a b=>match head_run k t with
      Some (Π A B)=>match execute a A,execute b B with
        Some C,Some D=>Some (Π C D)|_,_=>None end|_=>None end
  | LambdaProgram k a b=>match head_run k t with
      Some (lam A B)=>match execute a A,execute b B with
        Some C,Some D=>Some (lam C D)|_,_=>None end|_=>None end
  | ApplicationProgram k a b=>match head_run k t with
      Some (app A B)=>match execute a A,execute b B with
        Some C,Some D=>Some (app C D)|_,_=>None end|_=>None end
  end.

Fixpoint steps p : nat := match p with
  | SortProgram k|VariableProgram k=>k
  | ProductProgram k a b|LambdaProgram k a b|ApplicationProgram k a b=>k+steps a+steps b end.

Fixpoint program_of_standard {n t u} (p : @Std n t u) : Program :=
  match p with
  | std_sort _ _ h=>SortProgram (head_count h)
  | std_var _ _ h=>VariableProgram (head_count h)
  | std_pi _ _ _ _ _ h a b=>ProductProgram (head_count h) (program_of_standard a) (program_of_standard b)
  | std_lam _ _ _ _ _ h a b=>LambdaProgram (head_count h) (program_of_standard a) (program_of_standard b)
  | std_app _ _ _ _ _ h a b=>ApplicationProgram (head_count h) (program_of_standard a) (program_of_standard b)
  end.

Lemma head_run_exact n t u (h : @Head n t u) : head_run (head_count h) t=Some u.
Proof. induction h; cbn [head_count head_run]; [reflexivity|now rewrite e,IHh]. Qed.

Theorem standard_execution n t u (p : @Std n t u) : execute (program_of_standard p) t=Some u.
Proof.
  induction p; cbn [program_of_standard execute]; rewrite head_run_exact;
    try rewrite IHp1,IHp2; reflexivity.
Qed.

Theorem standard_steps n t u (p : @Std n t u) : steps (program_of_standard p)=count p.
Proof. induction p; cbn [program_of_standard steps count]; now rewrite ?IHp1,?IHp2. Qed.

Lemma head_run_complete k : forall n (t u : Term nat n), head_run k t=Some u ->
  exists h : Head t u,head_count h=k.
Proof.
  induction k as [|k IH]; intros n t u E; cbn [head_run] in E.
  - injection E as E; subst u; exists (head_refl t); reflexivity.
  - destruct (RkEval.head_step t) as [v|] eqn:EV; try discriminate.
    destruct (IH _ _ _ E) as [h Hh]; exists (head_cons t v u EV h); cbn [head_count]; now rewrite Hh.
Qed.

Theorem execution_complete p : forall n (t u : Term nat n), execute p t=Some u ->
  exists q : Std t u,count q=steps p.
Proof.
  induction p as [k|k|k a IHa b IHb|k a IHa b IHb|k a IHa b IHb]; intros n t u E;
    cbn [execute] in E; destruct (head_run k t) as [v|] eqn:EV; try discriminate;
    destruct (head_run_complete _ _ _ _ EV) as [h Hh]; destruct v; try discriminate.
  - injection E as E; subst u; exists (std_sort _ _ h); exact Hh.
  - injection E as E; subst u; exists (std_var _ _ h); exact Hh.
  - destruct (execute a v1) as [x|] eqn:EX; try discriminate;
      destruct (execute b v2) as [y|] eqn:EY; try discriminate; injection E as E; subst u.
    destruct (IHa _ _ _ EX) as [px Hx],(IHb _ _ _ EY) as [py Hy].
    exists (std_pi _ _ _ _ _ h px py); cbn [count steps]; now rewrite Hh,Hx,Hy.
  - destruct (execute a v1) as [x|] eqn:EX; try discriminate;
      destruct (execute b v2) as [y|] eqn:EY; try discriminate; injection E as E; subst u.
    destruct (IHa _ _ _ EX) as [px Hx],(IHb _ _ _ EY) as [py Hy].
    exists (std_lam _ _ _ _ _ h px py); cbn [count steps]; now rewrite Hh,Hx,Hy.
  - destruct (execute a v1) as [x|] eqn:EX; try discriminate;
      destruct (execute b v2) as [y|] eqn:EY; try discriminate; injection E as E; subst u.
    destruct (IHa _ _ _ EX) as [px Hx],(IHb _ _ _ EY) as [py Hy].
    exists (std_app _ _ _ _ _ h px py); cbn [count steps]; now rewrite Hh,Hx,Hy.
Qed.

Fixpoint encode p : code := match p with
  | SortProgram k=>Pair (Atom TSort) (encode_nat k)
  | VariableProgram k=>Pair (Atom TVar) (encode_nat k)
  | ProductProgram k a b=>Pair (Atom TPi) (Pair (encode_nat k) (Pair (encode a) (encode b)))
  | LambdaProgram k a b=>Pair (Atom TLam) (Pair (encode_nat k) (Pair (encode a) (encode b)))
  | ApplicationProgram k a b=>Pair (Atom TApp) (Pair (encode_nat k) (Pair (encode a) (encode b))) end.

Fixpoint decode c : option Program := match c with
  | Pair (Atom TSort) k=>option_map SortProgram (decode_nat k)
  | Pair (Atom TVar) k=>option_map VariableProgram (decode_nat k)
  | Pair (Atom TPi) (Pair k (Pair a b))=>match decode_nat k,decode a,decode b with
      Some j,Some p,Some q=>Some (ProductProgram j p q)|_,_,_=>None end
  | Pair (Atom TLam) (Pair k (Pair a b))=>match decode_nat k,decode a,decode b with
      Some j,Some p,Some q=>Some (LambdaProgram j p q)|_,_,_=>None end
  | Pair (Atom TApp) (Pair k (Pair a b))=>match decode_nat k,decode a,decode b with
      Some j,Some p,Some q=>Some (ApplicationProgram j p q)|_,_,_=>None end
  | _=>None end.

Theorem roundtrip p : decode (encode p)=Some p.
Proof. induction p; cbn [encode decode]; rewrite nat_roundtrip; now rewrite ?IHp1,?IHp2. Qed.

Theorem standard_code_size n t u (p : @Std n t u) :
  code_size (encode (program_of_standard p))<=5*nodes u+2*count p.
Proof.
  induction p; pose proof (nat_code_value_bound (head_count h));
    cbn [program_of_standard encode code_size nodes count]; lia.
Qed.

End StandardReductionPrograms.
Print Assumptions StandardReductionPrograms.head_run_exact.
Print Assumptions StandardReductionPrograms.standard_execution.
Print Assumptions StandardReductionPrograms.standard_steps.
Print Assumptions StandardReductionPrograms.head_run_complete.
Print Assumptions StandardReductionPrograms.execution_complete.
Print Assumptions StandardReductionPrograms.roundtrip.
Print Assumptions StandardReductionPrograms.standard_code_size.
