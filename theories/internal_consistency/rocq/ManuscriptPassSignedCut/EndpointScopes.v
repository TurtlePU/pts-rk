(** Derive the scopes of both endpoints of an arbitrary symbolic Context or
    Tree. In particular either transitivity child supplies the scope of the
    hidden midpoint, without a separate typing or erasure of that midpoint. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeCarrier ArithmeticSubstitutionScope
  ArithmeticFactTransport ArithmeticPrefixRules ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptProbeDepth Require Import ScopeNodes.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptObservationCost Require Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation sc W R n x := (fact R (Succ W) Scope [n;x]).
Definition scopes (e:env) n s t := And (sc (e 4) (e 5) n s) (sc (e 4) (e 5) n t).
Definition resources (e:env) := And (ScopeNodes.frame e) (Le (ArithmeticScopeCarrier.scope_limit (e 2)) (e 4)).
Lemma resources_sub e : subst_formula e (resources Var) = resources e.
Proof. unfold resources;cbn [subst_formula];rewrite ScopeNodes.frame_sub,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma resources_ren e f : rename_formula f (resources e) = resources (act f e).
Proof. rewrite <-(resources_sub e),ArithmeticFormulaActions.rename_subst_formula,resources_sub;reflexivity. Qed.
Lemma scopes_ren e n s t f : rename_formula f (scopes e n s t) =
  scopes (act f e) (rn f n) (rn f s) (rn f t).
Proof. unfold scopes;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition family_of (signed:bool) := if signed then DepthView.Signed else DepthView.Step.
Definition input (e:env) signed n key s t := fact (e 1) (Succ (e 0)) (opcode_of (family_of signed)) [n;key;s;t].
Definition task e signed n key s t := Imp (input e signed n key s t) (scopes e n s t).
Definition schema signed := task (fun i=>Var (4+i)) signed (Var 0) (Var 3) (Var 1) (Var 2).
Lemma matrix signed e key a : instance 3 schema signed e key a = task e signed (a 0) key (a 1) (a 2).
Proof. unfold instance,schema,task,input,scopes;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small signed : bounded (schema signed).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Definition prior_sc := past (both 3 schema).
Definition loc n s t i := nth i [n;s;t] Zero.
Local Lemma fits G e signed n key s t (d:derives G (input e signed n key s t)) :
  forall i, i<3 -> derives G (Le (loc n s t i) (e 0)).
Proof. intros [|[|[|i]]] h;first [exact (Payment.within _ _ _ _ _ 0 d)|exact (Payment.within _ _ _ _ _ 2 d)|
  exact (Payment.within _ _ _ _ _ 3 d)|lia]. Qed.
Local Lemma read_at G e signed n key s t (p:derives G (at_index (both 3 schema) e key))
 (d:derives G (input e signed n key s t)) : derives G (scopes e n s t).
Proof. pose proof (BoundedWalk.read _ _ _ signed _ _ _ p (fits _ _ _ _ _ _ _ d)) as a.
 rewrite matrix in a;exact (imp_elim _ _ _ a d). Qed.
Local Lemma recur G e root signed n key s t (p:derives G (prior_sc e root)) (lt:derives G (Le (Succ key) root))
 (d:derives G (input e signed n key s t)) : derives G (scopes e n s t).
Proof. pose proof (ArithmeticPrefixRules.use_row _ _ _ _ p lt) as row;rewrite prop_inst in row;exact (read_at _ _ _ _ _ _ _ row d). Qed.
Local Abbreviation fld r a i := (nth i (EquationProgram.fields r a) Zero).
Local Abbreviation old e := (fact (e 3) (Succ (e 2))).
Local Abbreviation child e := (fact (e 1) (Succ (e 0))).
Local Ltac components h := unfold resources,ScopeNodes.frame in h.
Local Lemma write G (e a:env) r
 (m:derives G (resources e)) (n:derives G (Le (a 0) (e 0)))
 (sb:derives G (Le (fld r a 2) (e 0))) (tb:derives G (Le (fld r a 3) (e 0)))
 (external:TypingViews.premises G (e 3) (Succ (e 2)) (EquationProgram.syntax r a))
 (ih:forall i op n key s t, nth_error (EquationProgram.child r a) i = Some (op,[n;key;s;t]) ->
   derives G (scopes e n s t)):
 derives G (scopes e (a 0) (fld r a 2) (fld r a 3)).
Proof.
  components m.
  assert (source:derives G (raw (e 2) (e 3))) by (pose proof (and_left _ _ _ m) as f;take f).
  assert (target:derives G (raw (e 4) (e 5))) by (pose proof (and_left _ _ _ m) as f;take f).
  assert (promote:forall op xs,derives G (old e op xs)->derives G (fact (e 5) (Succ (e 4)) op xs)).
  { intros op xs oldrow;eapply ArithmeticModelCarrier.original_fact;[|exact source|exact target|exact oldrow].
    pose proof (and_left _ _ _ m) as f;take f. }
  assert (pay:forall t,derives G (Le t (e 0))->derives G (Le (invoke Scope [a 0;t]) (e 4))).
  { intros t bound;eapply ArithmeticScopeCarrier.head_bound;[|exact n|exact bound].
    pose proof (and_left _ _ _ m) as f;take f. }
  destruct r as [|p|p| | | |].
  - pose (A:=external 0 _ _ eq_refl). pose (B:=external 1 _ _ eq_refl). pose (U:=external 2 _ _ eq_refl).
    apply and_intro.
    + eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);[exact target| |exact (promote _ _ U)|exact (pay _ sb)].
      eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode);
        [exact target|exact (promote _ _ A)|exact (promote _ _ B)|apply pay].
      eapply transitive;[apply ArithmeticCallBounds.forget_successor,DepthCalls.bin_left|exact sb].
    + eapply ArithmeticSubstitutionScope.scope_substitute;[exact (and_right _ _ _ m)|exact source|exact target|apply zero|
        exact B|exact (promote _ _ U)|exact (external 3 _ _ eq_refl)].
  - pose (kid:=ih 0 _ _ _ _ _ eq_refl). pose (spare:=promote _ _ (external 0 _ _ eq_refl)).
    destruct p;apply and_intro;first [eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode)|
      eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode)|
      eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode)];
      first [exact target|exact (and_left _ _ _ kid)|exact (and_right _ _ _ kid)|exact spare|exact (pay _ sb)|exact (pay _ tb)].
  - pose (kid:=ih 0 _ _ _ _ _ eq_refl). pose (spare:=promote _ _ (external 0 _ _ eq_refl)).
    destruct p;apply and_intro;first [eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode)|
      eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode)|
      eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode)];
      first [exact target|exact spare|exact (and_left _ _ _ kid)|exact (and_right _ _ _ kid)|exact (pay _ sb)|exact (pay _ tb)].
  - apply and_intro;exact (promote _ _ (external 0 _ _ eq_refl)).
  - exact (ih 0 _ _ _ _ _ eq_refl).
  - pose (kid:=ih 0 _ _ _ _ _ eq_refl);exact (and_intro _ _ _ (and_right _ _ _ kid) (and_left _ _ _ kid)).
  - pose (left:=ih 0 _ _ _ _ _ eq_refl);pose (right:=ih 1 _ _ _ _ _ eq_refl).
    exact (and_intro _ _ _ (and_left _ _ _ left) (and_right _ _ _ right)).
Qed.

Local Lemma scan G e a r root (h:derives G (prior_sc e root)) (v:derives G (Eq (fld r a 1) root))
 (rows:TypingViews.premises G (e 1) (Succ (e 0)) (EquationProgram.child r a)):
 forall i op n key s t,nth_error (EquationProgram.child r a) i=Some (op,[n;key;s;t]) -> derives G (scopes e n s t).
Proof.
 intros i op n key s t hit. pose proof (rows i _ _ hit) as row.
 assert (cost:derives G (Le (Succ key) root)).
 { eapply right_equality;[exact v|]. destruct r as [|p|p| | | |], i as [|[|[|i]]];
   cbn [EquationProgram.child nth_error] in hit;try discriminate;try (destruct i;discriminate);
   inversion hit;subst;first [apply DepthCalls.bin_left|apply DepthCalls.bin_right|apply ArithmeticPairDeductions.right_bound]. }
 destruct r as [|p|p| | | |], i as [|[|[|i]]];
 cbn [EquationProgram.child nth_error] in hit;try discriminate;try (destruct i;discriminate);
 inversion hit;subst;first [exact (recur _ e root true _ _ _ _ h cost row)|exact (recur _ e root false _ _ _ _ h cost row)].
Qed.
Local Lemma depth r a : fld r a 0 = a 0.
Proof. destruct r;reflexivity. Qed.
Local Lemma signed_entry b i (member:In i (DepthView.groups (family_of b))) :
 match i with DepthView.Equation _ => True | _ => False end.
Proof. destruct b;cbn [family_of groups In map] in member;repeat destruct member as [<-|member];try contradiction;exact I. Qed.
Local Lemma point G e root signed (m:derives G (subst_formula e (resources Var))) (p:derives G (prior_sc e root)) :
 derives G (instance 3 schema signed e root Var).
Proof.
 rewrite resources_sub in m;rewrite matrix;apply imp_intro.
 match goal with |-derives (?F::?I) _ => pose proof (here I F) as original;
   pose proof (under _ F _ m) as fixed;pose proof (under _ F _ p) as hist end.
 eapply (DepthView.inspect _ (e 0) (e 3) (Succ (e 2)) (e 1) (family_of signed) _ _
   (and_left _ _ _ (and_left _ _ _ fixed)) original).
 intros i inc J f mv bounds fields kids ext guard;pose proof (signed_entry _ _ inc) as entry;
   destruct i as [| | | | |r];try contradiction.
 pose proof (mv _ fixed) as fund;rewrite resources_ren in fund.
 pose proof (mv _ hist) as prior;unfold prior_sc in prior;rewrite past_ren in prior.
 pose proof (mv _ original) as copied;unfold input in copied;rewrite fact_rename in copied;cbn [map] in copied.
 pose proof (fields 0) as nd;pose proof (fields 1) as ky;pose proof (fields 2) as xs;pose proof (fields 3) as ys.
 change (derives J (Eq (fld r Var 0) (rn f (Var 0)))) in nd;rewrite depth in nd.
 change (derives J (Eq (fld r Var 1) (rn f root))) in ky.
 change (derives J (Eq (fld r Var 2) (rn f (Var 1)))) in xs.
 change (derives J (Eq (fld r Var 3) (rn f (Var 2)))) in ys.
 pose (ns:=left_equality _ _ _ _ (symmetry _ _ _ nd) (Payment.within _ _ _ _ _ 0 copied)).
 pose (ss:=left_equality _ _ _ _ (symmetry _ _ _ xs) (Payment.within _ _ _ _ _ 2 copied)).
 pose (ts:=left_equality _ _ _ _ (symmetry _ _ _ ys) (Payment.within _ _ _ _ _ 3 copied)).
 pose (d:=write J (act f e) Var r fund ns ss ts ext (scan _ _ _ r _ prior ky kids)).
 rewrite scopes_ren;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ d)];exact (nd,(xs,tt)).
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ d)];exact (nd,(ys,tt)).
Qed.
Theorem endpoints G e signed n key s t (fund:derives G (resources e)) (row:derives G (input e signed n key s t)) :
 derives G (scopes e n s t).
Proof.
 pose proof (BoundedWalk.all 3 schema (resources Var) small point G e ltac:(rewrite resources_sub;exact fund)) as all.
 pose proof (all_elim _ _ key all) as at_key;rewrite prop_inst in at_key;exact (read_at _ _ _ _ _ _ _ at_key row).
Qed.
Print Assumptions endpoints.
