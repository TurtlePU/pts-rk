(** Introduction rules for the pass and its post-child link in the same
    least table. Raw facts are read exclusively from the original model. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction
  ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornArguments ArithmeticFiniteComprehension ArithmeticDiscreteOrder ArithmeticCallBounds
  ArithmeticCallSyntax ArithmeticCallArguments ArithmeticPrefixRules ArithmeticInductionSyntax
  ArithmeticFiniteLeastRelation ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticPositiveClosureSyntax ArithmeticSourceModelWitnesses ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Import DegreeProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.
Local Abbreviation env := (nat -> term).
Definition facts H n (qs : list (opcode*list term)) :=
  ArithmeticClauseInvariant.formulas (map (fun q=>fact H n (fst q) (snd q)) qs).
Definition condition k (a : env) := match k with
  | compare below => Le (Succ (a 10)) (a 0) | compare hit => Eq (a 10) (a 0)
  | compare above => Le (Succ (a 0)) (a 10) | _=>Eq Zero Zero end.

Lemma values G H n qs : derives G (facts H n qs) ->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate H n) (map DegreeProgram.call qs)).
Proof.
  induction qs as [|[op xs] qs IH]; [exact (fun h=>h)|].
  unfold facts in *; cbn [map DegreeProgram.call fst snd ArithmeticClauseInvariant.values ArithmeticClauseInvariant.formulas];
    rewrite ArithmeticHornInstanceSyntax.predicate_inst.
  intro P; apply and_intro; [exact (and_left _ _ _ P)|apply IH; exact (and_right _ _ _ P)].
Qed.
Definition width k := ArithmeticClauseFormula.local_count (body (DegreeProgram.rule k)).
Definition valid k := In k instructions.
Definition same (p q : instruction) : {p=q}+{p<>q}.
Proof. decide equality; decide equality. Defined.
Fixpoint ordinal k (xs : list instruction) := match xs with
  | []=>0 | x::tail=>if same k x then 0 else S (ordinal k tail) end.
Lemma admitted_index k : valid k -> nth_error DegreeProgram.program (ordinal k instructions) = Some (DegreeProgram.rule k).
Proof.
  unfold valid,DegreeProgram.program; generalize instructions; induction l; [contradiction|].
  intros [E|H]; cbn [ordinal map]; destruct (same k a); subst; try reflexivity; try contradiction.
  apply IHl,H.
Qed.
Definition arity k := match k with
  | frozen _=>4 | mismatch _ q=>match q with universe|index=>4|_=>5 end
  | body_pass=>8 | children_pass=>14 | rigid _=>6 | unmarked _=>7
  | bad_tag _=>8 | bad_left _|bad_right _=>9
  | compare hit=>13 | compare _=>11 end.
Lemma widths k : width k = arity k.
Proof. destruct k; repeat match goal with q:shape |- _=>destruct q|q:outcome|-_=>destruct q end;
  vm_compute;reflexivity. Qed.
Lemma rec_calls k : recursive (DegreeProgram.rule k) = map DegreeProgram.call (inner k Var).
Proof. destruct k; try reflexivity; destruct k; reflexivity. Qed.
Lemma ext_calls k : external (DegreeProgram.rule k) = map DegreeProgram.call (original k Var).
Proof. destruct k; try reflexivity; destruct k; reflexivity. Qed.
Local Ltac act :=
  repeat first [rewrite ArithmeticCallSyntax.invoke_subst|rewrite ArithmeticTypedVariable.unary_subst|
    rewrite ArithmeticContextInsertionSyntax.binary_subst|
    progress cbn [map fst snd DegreeProgram.call project pass_args link_args stay form operation inner original
                  SubjectTags.grades subst_term assign arity Nat.ltb Nat.leb]].
Definition install G V W U H k a (ok:valid k) (M:derives G (table V W U H))
  (B:forall i,i<width k -> derives G (Le (a i) V))
  (headroom:derives G (Le (invoke (operation k) (project a k)) V))
  (I:derives G (facts H (Succ V) (inner k a)))
  (O:derives G (facts U (Succ W) (original k a)))
  (C:derives G (condition k a)):
  derives G (fact H (Succ V) (operation k) (project a k)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G DegreeProgram.program (DegreeProgram.rule k) _ V U (Succ W) H (Succ V) a);
    [apply admitted_index,ok|exact M|exact B| | | | |apply ArithmeticSuccessorDeductions.successor_monotone,headroom].
  - change (derives G (Eq (subst_term (assign (width k) a) (invoke (operation k) (project Var k)))
                         (invoke (operation k) (project a k)))).
    rewrite widths,ArithmeticCallSyntax.invoke_subst.
    destruct k; repeat match goal with q:shape |- _=>destruct q|q:outcome|-_=>destruct q end;
      act; apply eq_reflexivity.
  - change (derives G (subst_formula (assign (width k) a) (ArithmeticClauseInvariant.tests (body (DegreeProgram.rule k))))).
    rewrite widths. destruct k; try apply eq_reflexivity; destruct k; apply and_intro;
      first [exact C|apply eq_reflexivity].
  - rewrite rec_calls. fold (width k); rewrite widths.
    pose proof (values _ _ _ _ I) as P. destruct k; try exact P; act; exact P.
  - rewrite ext_calls. fold (width k); rewrite widths.
    pose proof (values _ _ _ _ O) as P. destruct k; try exact P; destruct k; act; exact P.
Qed.

Local Abbreviation rn := rename_term.
Local Abbreviation moved := ArithmeticSourceModelWitnesses.extends.
Definition outcome_rows G H n qs := forall i op xs, nth_error qs i = Some (op,xs) ->
  derives G (fact H n op xs).

Lemma query_at qs i op xs (I:nth_error qs i = Some (op,xs)) :
  nth i (map DegreeProgram.call qs) Zero = invoke op xs.
Proof.
  revert qs I; induction i; intros [|p qs] E; inversion E; subst; try reflexivity.
  exact (IHi qs E).
Qed.
Lemma query_length qs i op xs (I:nth_error qs i = Some (op,xs)) :
  i < length (map DegreeProgram.call qs).
Proof. rewrite length_map; apply nth_error_Some; rewrite I; discriminate. Qed.

Definition inspect G V W U H op xs Z (M:derives G(table V W U H))
  (X:derives G(fact H (Succ V) op xs))
  (use:forall k,valid k -> operation k = op -> forall J f a, moved G J f ->
    (forall i, derives J (Eq (nth i (project a k) Zero) (rn f (nth i xs Zero)))) ->
    derives J (condition k a) ->
    outcome_rows J (rn f H) (Succ (rn f V)) (inner k a) ->
    outcome_rows J (rn f U) (Succ (rn f W)) (original k a) -> derives J (rename_formula f Z)):
  derives G Z.
Proof.
  eapply ArithmeticRelativeHornCases.run; [|eapply ArithmeticRelativeHornCases.member_instance;
    [exact M|exact (and_left _ _ _ X)|exact (and_right _ _ _ X)]].
  change (ArithmeticRelativeHornCases.branches (map DegreeProgram.rule instructions)
     G V U (Succ W) H (Succ V) (invoke op xs) Z).
  assert (each : forall k, valid k -> ArithmeticRelativeHornCases.branch (DegreeProgram.rule k)
     G V U (Succ W) H (Succ V) (invoke op xs) Z).
  { intros k ok. unfold ArithmeticRelativeHornCases.branch.
    set (r:=DegreeProgram.rule k); set (n:=width k).
    pose (D:=here (ArithmeticBoundedQuantifierBlocks.context n V G)
        (ArithmeticRelativeHornActions.matrix r U (Succ W) H (Succ V) (invoke op xs))).
    destruct (Nat.eq_dec (opcode_number (operation k)) (opcode_number op)) as [same|bad].
    2:{ apply false_elim. pose proof (and_left _ _ _ D) as E.
        change (derives _ (Eq (invoke (operation k) (project Var k))
             (ArithmeticClauseFormula.up n (invoke op xs)))) in E || idtac.
        eapply (ArithmeticCallBounds.different_calls _ (operation k) op (project Var k) (map (rn (fun i=>n+i)) xs) bad).
        unfold ArithmeticClauseFormula.up in E; rewrite <- ArithmeticCallSyntax.invoke_rename; exact E. }
    apply opcode_injective in same. apply (use k ok same _ (fun i=>n+i) Var (ArithmeticSourceModelWitnesses.under_block n G V _)).
    - intro i. subst op. exact (ArithmeticRelativeHornArguments.argument _ r U (Succ W) H (Succ V)
         (operation k) (project Var k) xs i eq_refl D).
    - pose proof (ArithmeticRelativeHornArguments.tests _ _ _ _ _ _ _ D) as C.
      destruct k; try apply eq_reflexivity; destruct k; exact (and_left _ _ _ C).
    - intros i o ys eqi.
      eapply (ArithmeticRelativeHornArguments.recursive_premise _ r U (Succ W) H (Succ V) _ i o ys);
        [unfold r;rewrite rec_calls; eapply query_length,eqi|
         unfold r;rewrite rec_calls;apply query_at,eqi|exact D].
    - intros i o ys eqi.
      eapply (ArithmeticRelativeHornArguments.external_premise _ r U (Succ W) H (Succ V) _ i o ys);
        [unfold r;rewrite ext_calls; eapply query_length,eqi|
         unfold r;rewrite ext_calls;apply query_at,eqi|exact D]. }
  generalize (fun k (v:In k instructions)=>each k v).
  generalize instructions; induction l; intro get; [exact tt|].
  split; [apply get;left;reflexivity|apply IHl;intros k ok;apply get;right;exact ok].
Qed.

Lemma table_ren V W U H f : rename_formula f (table V W U H) =
  table (rn f V) (rn f W) (rn f U) (rn f H).
Proof. unfold table; rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename; reflexivity. Qed.
Lemma condition_ren k a f : rename_formula f (condition k a)=condition k (fun i=>rn f (a i)).
Proof. destruct k; try reflexivity; destruct k; reflexivity. Qed.
Local Ltac shapes := repeat match goal with q:shape |- _=>destruct q|q:outcome |- _=>destruct q end.
Lemma project_ren k a f : map (rn f) (project a k) = project (fun i=>rn f (a i)) k.
Proof.
  destruct k; shapes; cbn [project pass_args link_args stay form map];
   unfold SubjectTags.grades; repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|
   rewrite ArithmeticArgumentPruning.unary_rename]; reflexivity.
Qed.
Definition rename_query f (q:opcode*list term) := (fst q,map (rn f) (snd q)).
Lemma inner_ren k a f : map (rename_query f) (inner k a) = inner k (fun i=>rn f (a i)).
Proof. destruct k; reflexivity. Qed.
Lemma original_ren k a f : map (rename_query f) (original k a) = original k (fun i=>rn f (a i)).
Proof. destruct k; try reflexivity; destruct k; reflexivity. Qed.
Lemma lift_rows G J f H n qs (m:moved G J f) (D:outcome_rows G H n qs):
  outcome_rows J (rn f H) (rn f n) (map (rename_query f) qs).
Proof.
  intros i op xs E. rewrite nth_error_map in E; destruct (nth_error qs i) as [[o ys]|] eqn:K; inversion E; subst.
  pose proof (m _ (D _ _ _ K)) as R; rewrite fact_rename in R; exact R.
Qed.
Lemma lift_args G J f g a xs k (m:moved G J f)
  (D:forall i,derives G (Eq (nth i (project a k) Zero) (rn g (nth i xs Zero)))) :
  forall i,derives J (Eq (nth i (project (fun j=>rn f (a j)) k) Zero)
                      (rn (fun j=>f (g j)) (nth i xs Zero))).
Proof.
  intro i. rewrite <-project_ren,ArithmeticArgumentPruning.nth_rename.
  pose proof (m _ (D i)) as E; cbn [rename_formula] in E; rewrite rename_term_comp in E; exact E.
Qed.

Definition inspect_pair G V W U H op xs ys Z (M:derives G(table V W U H))
  (X:derives G(fact H (Succ V) op xs)) (Y:derives G(fact H (Succ V) op ys))
  (use:forall k l,valid k -> valid l -> operation k=op -> operation l=op ->
    forall J f a b, moved G J f ->
    (forall i,derives J(Eq (nth i (project a k) Zero) (rn f (nth i xs Zero)))) ->
    (forall i,derives J(Eq (nth i (project b l) Zero) (rn f (nth i ys Zero)))) ->
    derives J(condition k a) -> derives J(condition l b) ->
    outcome_rows J (rn f H) (Succ (rn f V)) (inner k a) ->
    outcome_rows J (rn f H) (Succ (rn f V)) (inner l b) ->
    outcome_rows J (rn f U) (Succ (rn f W)) (original k a) ->
    outcome_rows J (rn f U) (Succ (rn f W)) (original l b) -> derives J(rename_formula f Z)):
  derives G Z.
Proof.
  eapply (inspect _ _ _ _ _ _ _ _ M X);intros k ok o J f a m E C I O.
  pose proof (m _ M) as MM;rewrite table_ren in MM.
  pose proof (m _ Y) as YY;rewrite fact_rename in YY.
  eapply (inspect _ _ _ _ _ _ _ _ MM YY);intros l ol p K g b h F D L R.
  rewrite ArithmeticDomainSyntax.rename_formula_comp.
  eapply (use k l ok ol o p K (fun i=>g(f i)) (fun j=>rn g (a j)) b).
  - intros A P;pose proof (h _ (m _ P)) as Q;now rewrite ArithmeticDomainSyntax.rename_formula_comp in Q.
  - exact (lift_args _ _ _ _ _ _ _ h E).
  - intro i;pose proof (F i) as Q; rewrite ArithmeticArgumentPruning.nth_rename,rename_term_comp in Q;exact Q.
  - rewrite <-condition_ren;apply h,C.
  - exact D.
  - pose proof (lift_rows _ _ _ _ _ _ h I) as P;cbn [rename_term] in P;rewrite inner_ren,!rename_term_comp in P;exact P.
  - rewrite !rename_term_comp in L;exact L.
  - pose proof (lift_rows _ _ _ _ _ _ h O) as P;cbn [rename_term] in P;rewrite original_ren,!rename_term_comp in P;exact P.
  - rewrite !rename_term_comp in R;exact R.
Qed.
