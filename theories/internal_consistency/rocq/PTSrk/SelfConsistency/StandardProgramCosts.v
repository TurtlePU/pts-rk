(** Costed execution of the finite standard-reduction programs. A program
    node charges four control/constructor operations in addition to the head
    loop and its children; head substitution includes actual binder lifting. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSyntaxBounds
  StandardReductionPrograms StandardWitnessBounds StandardHeadCosts.

Module StandardProgramCosts.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessBounds.StandardWitnessBounds
  StandardHeadCosts.StandardHeadCosts.

Fixpoint execute_costed p {n} (t : Term nat n) : option (Term nat n)*nat :=
  match p with
  | SortProgram k=>let '(o,c):=head_run_costed k t in
      (match o with Some (𝓤 i)=>Some (𝓤 i)|_=>None end,c+4)
  | VariableProgram k=>let '(o,c):=head_run_costed k t in
      (match o with Some (var i)=>Some (var i)|_=>None end,c+4)
  | ProductProgram k a b=>let '(o,c):=head_run_costed k t in match o with
      Some (Π A B)=>let '(x,cx):=execute_costed a A in let '(y,cy):=execute_costed b B in
        (match x,y with Some X,Some Y=>Some (Π X Y)|_,_=>None end,c+cx+cy+4)
    | _=>(None,c+4) end
  | LambdaProgram k a b=>let '(o,c):=head_run_costed k t in match o with
      Some (lam A B)=>let '(x,cx):=execute_costed a A in let '(y,cy):=execute_costed b B in
        (match x,y with Some X,Some Y=>Some (lam X Y)|_,_=>None end,c+cx+cy+4)
    | _=>(None,c+4) end
  | ApplicationProgram k a b=>let '(o,c):=head_run_costed k t in match o with
      Some (app A B)=>let '(x,cx):=execute_costed a A in let '(y,cy):=execute_costed b B in
        (match x,y with Some X,Some Y=>Some (app X Y)|_,_=>None end,c+cx+cy+4)
    | _=>(None,c+4) end end.

Theorem execute_costed_correct p : forall n (t : Term nat n),fst (execute_costed p t)=execute p t.
Proof.
  induction p as [k|k|k a IHa b IHb|k a IHa b IHb|k a IHa b IHb]; intros n t;
    cbn [execute_costed execute]; pose proof (head_run_costed_correct k n t) as H;
    destruct (head_run_costed k t) as [o c]; cbn [fst] in H; rewrite <- H;
    destruct o as [v|]; try reflexivity; destruct v; try reflexivity.
  all: pose proof (IHa _ v1) as EA; pose proof (IHb _ v2) as EB;
    destruct (execute_costed a v1) as [x cx]; destruct (execute_costed b v2) as [y cy];
    cbn [fst] in EA,EB|-*; now rewrite <-EA,<-EB.
Qed.

Lemma nested_budget n (t v : Term nat n) k a b : head_run k t=Some v ->
  forall m (x : Term nat m),encodingSize x<=encodingSize v ->
  encodingSize x^(3^a)<=encodingSize t^(3^(k+a+b)).
Proof.
  intros H m x HX; apply (powered_budget _ _ k a (k+a+b)); [apply encoding_positive| |lia].
  pose proof (head_run_encoding _ _ _ _ H); lia.
Qed.

Lemma head_budget s k a b : 1<=s -> s^(3^k)<=s^(3^(k+a+b)).
Proof. intro HS; apply Nat.pow_le_mono_r; [lia|apply Nat.pow_le_mono_r; lia]. Qed.

Lemma merged_cost k a b x y c ca cb R :
  c<=S k*(R+1) -> ca<=(a+x)*(R+5) -> cb<=(b+y)*(R+5) ->
  c+ca+cb+4<=(k+a+b+S (x+y))*(R+5).
Proof. intros; nia. Qed.

Theorem execute_costed_bound p : forall n (t u : Term nat n),execute p t=Some u ->
  snd (execute_costed p t)<=(steps p+nodes u)*(head_charge (encodingSize t^(3^steps p))+5).
Proof.
  induction p as [k|k|k a IHa b IHb|k a IHa b IHb|k a IHa b IHb]; intros n t u E;
    cbn [execute] in E; destruct (head_run k t) as [v|] eqn:EV; try discriminate;
    destruct v; try discriminate.
  1: { injection E as E; subst u; pose proof (head_run_costed_bound _ _ _ _ EV) as H.
    cbn [execute_costed steps]; destruct (head_run_costed k t); cbn [snd nodes] in H|-*; nia. }
  1: { injection E as E; subst u; pose proof (head_run_costed_bound _ _ _ _ EV) as H.
    cbn [execute_costed steps]; destruct (head_run_costed k t); cbn [snd nodes] in H|-*; nia. }
  all: destruct (execute a v1) as [x|] eqn:EX; try discriminate;
    destruct (execute b v2) as [y|] eqn:EY; try discriminate; injection E as E; subst u.
  all: pose proof (IHa _ _ _ EX) as HA; pose proof (IHb _ _ _ EY) as HB;
    pose proof (head_run_costed_bound _ _ _ _ EV) as HH;
    pose proof (head_run_costed_correct k n t) as EH;
    pose proof (nested_budget _ _ _ k (steps a) (steps b) EV _ v1 ltac:(cbn [encodingSize]; lia)) as BA;
    pose proof (nested_budget _ _ _ k (steps b) (steps a) EV _ v2 ltac:(cbn [encodingSize]; lia)) as BB;
    replace (k+steps b+steps a) with (k+steps a+steps b) in BB by lia;
    pose proof (head_budget (encodingSize t) k (steps a) (steps b) (encoding_positive _ t)) as BH;
    pose proof (head_charge_mono _ _ BA) as CA; pose proof (head_charge_mono _ _ BB) as CB;
    pose proof (head_charge_mono _ _ BH) as CH.
  all: cbn [execute_costed steps]; destruct (head_run_costed k t) as [o c]; cbn [fst] in EH;
    rewrite EV in EH; subst o;
    destruct (execute_costed a v1) as [ox cx]; destruct (execute_costed b v2) as [oy cy];
    cbn [snd] in HA,HB,HH|-*; cbn [nodes]; eapply merged_cost.
  all: nia.
Qed.

Corollary execute_costed_uniform p n (t u : Term nat n) K S : execute p t=Some u ->
  steps p<=K -> encodingSize t<=S ->
  snd (execute_costed p t)<=(K+S^(3^K))*(head_charge (S^(3^K))+5).
Proof.
  intros E HK HS; pose proof (execute_costed_bound _ _ _ _ E) as HC.
  pose proof (execution_encoding _ _ _ _ E) as HU; pose proof (nodes_encoding _ u) as HN.
  assert (HP : encodingSize t^(3^steps p)<=S^(3^K)).
  { eapply Nat.le_trans; [apply Nat.pow_le_mono_l; exact HS|].
    apply Nat.pow_le_mono_r; [pose proof (encoding_positive _ t); lia|apply Nat.pow_le_mono_r; lia]. }
  pose proof (head_charge_mono _ _ HP); nia.
Qed.

End StandardProgramCosts.
Print Assumptions StandardProgramCosts.execute_costed_correct.
Print Assumptions StandardProgramCosts.nested_budget.
Print Assumptions StandardProgramCosts.head_budget.
Print Assumptions StandardProgramCosts.merged_cost.
Print Assumptions StandardProgramCosts.execute_costed_bound.
Print Assumptions StandardProgramCosts.execute_costed_uniform.
