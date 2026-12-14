(** Standard ground coverage, search over all margins and stages, and a
    diagonal in the accepted Hw grammar. The only machine-representation
    obligation in the PTS separation theorem concerns the concrete Boolean
    program [run_code], on arbitrary inputs. *)
From Stdlib Require Import Arith.PeanoNat Arith.Cantor Bool.Bool NArith.NArith Lia Logic.ConstructiveEpsilon.
From Hw Require Import HSetoidSemantics Syntax Theories ArithmeticGraphs ArithmeticSemantics
  EAInterpretation HSetSemantics FullNATInterpretation BinaryCodec SyntaxCodec.
From AppendixA Require FiniteModel.
From ModelTruth Require Assignment.
From CutTransfer Require Prefix Transfer.
From FiniteReflection Require Diagram Specialize.
From Interpretation_of_R.functional Require DirectRFirstOrder DirectRTheorem7.
From EqualityPatterns Require FiniteTruth.
From Pi1Reification Require Levels.
From Pi1Stages Require Search.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition packet phi i :=
 let '(m,w):=Cantor.of_nat i in Search.accepts (full_nat_translation m phi) w.
Definition ground phi := forall m k,Levels.level phi m k.
Definition coverage := forall phi,pi1_pred_sentenceb phi=true->ground phi->
 exists m,inhabited (Transfer.family (full_nat_translation m phi)).

Lemma packet_family phi :
 (exists i,packet phi i=true) <-> exists m,inhabited (Transfer.family (full_nat_translation m phi)).
Proof.
 split.
 - intros [i yes];unfold packet in yes;destruct(Cantor.of_nat i)as [m w].
   exists m;apply Search.exact_family;now exists w.
 - intros [m family];apply Search.exact_family in family as [w yes].
   exists (Cantor.to_nat (m,w));unfold packet;now rewrite Cantor.cancel_of_to.
Qed.

Lemma ground_truth (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true):
 ground phi <-> Levels.truth phi.
Proof.
 split.
 - intro tests;apply (proj1(Levels.cofinal_truth classic phi syntax 0)).
   intro low;exists low;split;[apply Nat.le_refl|apply tests].
 - intros standard m k;exact (Levels.small_domain classic phi syntax standard _
     (FiniteModel.base_model k) _ (Levels.finite_missing k) m _).
Qed.

Lemma packet_sound (classic:h_classical) phi (syntax:pi1_pred_sentenceb phi=true) i :
 packet phi i=true -> Levels.truth phi.
Proof.
 intro yes;destruct(proj1(packet_family phi)(ex_intro _ i yes))as [m [[b later]]].
 apply(proj1(Levels.cofinal_truth classic phi syntax m)).
 intro low;exists low;split;[apply Nat.le_refl|].
 exact (@FiniteTruth.every_level phi m b (later b (Nat.le_refl b)) low).
Qed.

Definition recognizes_truth := forall phi,pi1_pred_sentenceb phi=true->
 (Levels.truth phi <-> exists i,packet phi i=true).
Theorem coverage_iff (classic:h_classical) : coverage <-> recognizes_truth.
Proof.
 split.
 - intros all phi ok;split;[intro true_phi;apply packet_family,all;
    [exact ok|now apply (ground_truth classic phi ok)]|].
   intros [i accepted];exact(packet_sound classic phi ok i accepted).
 - intros all phi ok tests;apply packet_family,(all phi ok).
   now apply (ground_truth classic phi ok).
Qed.

(** Both tests below are executable, and [trial] rejects malformed inputs
    at once. Coverage affects termination only. *)
Definition fails_level phi i :=
 if FiniteModel.sat_dec i (full_nat_translation 0 phi) (Assignment.get i 0)
 then false else true.

Lemma failed_level phi i : fails_level phi i=true <-> ~Levels.level phi 0 i.
Proof.
 change (fails_level phi i=true <->
   ~hs_formula_denote (FiniteModel.model i) (Assignment.get i 0) (full_nat_translation 0 phi)).
 unfold fails_level;destruct(FiniteModel.sat_dec _ _ _);intuition discriminate.
Qed.

Local Opaque fails_level packet Levels.level Levels.truth pi1_pred_sentenceb.
Definition trial phi i : option bool :=
 if pi1_pred_sentenceb phi then
   if packet phi i then Some true else if fails_level phi i then Some false else None
 else Some false.

Definition target phi := pi1_pred_sentenceb phi=true /\ Levels.truth phi.
Lemma trial_correct (classic:h_classical) phi i answer (found:trial phi i=Some answer):
 (answer=true <-> target phi).
Proof.
 unfold trial in found;unfold target;destruct(pi1_pred_sentenceb phi)eqn:ok.
 - destruct(packet phi i)eqn:yes.
   + inversion found;subst;split;[intros _;split;[reflexivity|exact(packet_sound classic phi ok i yes)]|intros _;reflexivity].
   + destruct(fails_level phi i)eqn:no;inversion found;subst.
     split;[discriminate|]. intros [_ standard];exfalso.
     exact (proj1(failed_level phi i) no (proj2(ground_truth classic phi ok) standard 0 i)).
 - inversion found;subst;intuition discriminate.
Qed.

Lemma trial_total (classic:h_classical) (all:coverage) phi :
 exists i,trial phi i<>None.
Proof.
 destruct(pi1_pred_sentenceb phi)eqn:ok;[|exists 0;unfold trial;rewrite ok;discriminate].
 destruct(classic (Levels.truth phi \/ ~Levels.truth phi) ltac:(tauto))as [h|bad].
 - destruct(proj1(proj1(coverage_iff classic) all phi ok) h)as [i yes].
   exists i;unfold trial;rewrite ok,yes;discriminate.
 - assert(failure:exists i,fails_level phi i=true).
   { apply classic;intro none;apply bad,(proj1(Levels.cofinal_truth classic phi ok 0)).
     intro i;exists i;split;[apply Nat.le_refl|].
     apply classic;intro missing;apply none;exists i;now apply failed_level. }
   destruct failure as [i fails];exists i;unfold trial;rewrite ok,fails;destruct(packet phi i);discriminate.
Qed.

Definition emitted (o:option bool) : {o<>None}+{~o<>None}.
Proof. destruct o;[left;discriminate|right;intros impossible;apply impossible;reflexivity]. Defined.

Definition decide (classic:h_classical) (all:coverage) phi : {target phi}+{~target phi}.
Proof.
 destruct (constructive_indefinite_ground_description_nat
   (fun i=>trial phi i<>None) (fun i=>emitted (trial phi i))
   (trial_total classic all phi)) as [i terminates].
 destruct(trial phi i) as [[|]|] eqn:answer.
 - left;apply (proj1(trial_correct classic _ _ _ answer));reflexivity.
 - right;intros h;apply (proj2(trial_correct classic _ _ _ answer)) in h;discriminate.
 - contradiction.
Defined.

(** The input code is named using only zero, successor, and quantifiers
    bounded by the value being named. No constants are added to TPred. *)
Local Transparent Levels.truth pi1_pred_sentenceb packet.
Fixpoint name n : formula :=
 match n with
 | 0=>Rel1 0 (Var 0)
 | S j=>bounded_exists (Var 0) (And (Rel2 1 (Var 0) (Var 1)) (name j))
 end.

Lemma name_language n : formula_wf TPred (name n)=true.
Proof.
 induction n;[reflexivity|]. change (true && (true && formula_wf TPred (name n))=true).
 now rewrite IHn.
Qed.
Lemma name_scope n : forall d,scoped (S d) (name n)=true.
Proof.
 induction n;intro d;[reflexivity|]. apply bounded_exists_scoped;[reflexivity|].
 change (true && scoped (S(S d)) (name n)=true). apply IHn.
Qed.
Lemma name_bounded n : bounded (name n).
Proof. induction n;[constructor|apply bounded_exists_bounded,arithmetic_bounded_and;constructor || assumption]. Qed.

Lemma name_value (classic:h_classical) n rho :
 predicate_arithmetic_denote rho (name n) <-> rho 0=N.of_nat n.
Proof.
 revert rho;induction n;intro rho;[reflexivity|].
 change ((~forall y,(y<=rho 0%nat)%N ->
    ~ (~ (N.succ y=rho 0 -> ~predicate_arithmetic_denote (extend_valuation y rho) (name n))))
    <-> rho 0=N.of_nat (S n)).
 rewrite Nat2N.inj_succ.
 split.
 - intro yes;apply classic;intro diff;apply yes;intros y _ conj.
   apply (proj1(h_classical_and classic _ _)) in conj as [eq prev].
   apply IHn in prev;change (y=N.of_nat n) in prev;congruence.
 - intros eq absent. apply(absent (N.of_nat n));[lia|].
   apply (proj2(h_classical_and classic _ _));split;[now symmetry|].
   apply IHn;reflexivity.
Qed.

Definition code (p:formula) := Npos(tree_code(enc_formula p)).
Definition decode c :=
 match c with
 | N0=>None
 | Npos key=>match decode_code key with Some t=>dec_formula t | None=>None end
 end.
Lemma decode_own p : decode(code p)=Some p.
Proof. unfold code,decode;now rewrite tree_code_roundtrip,formula_decode_encode. Qed.

(** The four variables of the open computation graph, in de Bruijn order,
    are the formula code, margin, certificate word and computation trace. *)
Definition slots rho (c m w t:N) :=
 extend_valuation c (extend_valuation m (extend_valuation w (extend_valuation t rho))).
Definition body_ok g := formula_wf TPred g=true /\ scoped 4 g=true /\ bounded g.
Definition deny g c := All(All(All(All(Not(And (name(N.to_nat c)) g))))).
Lemma deny_accepted g c (ok:body_ok g) : pi1_pred_sentenceb (deny g c)=true.
Proof.
 destruct ok as [wf [scope bd]]. unfold pi1_pred_sentenceb;apply andb_true_iff;split.
 - apply andb_true_iff;split.
   + change (formula_wf TPred (name(N.to_nat c)) && formula_wf TPred g=true).
     now rewrite name_language,wf.
   + change (scoped 4 (name(N.to_nat c)) && scoped 4 g=true).
     now rewrite name_scope,scope.
 - assert(matrix:boundedb(Not(And (name(N.to_nat c)) g))=true)
     by (apply boundedb_complete,B_Not,arithmetic_bounded_and;auto using name_bounded).
   assert (lift:forall p,pi1_matrixb p=true->pi1_matrixb (All p)=true).
   { intros p pass;change (boundedb(All p) || pi1_matrixb p=true);now rewrite pass,orb_true_r. }
   unfold deny;do 4 apply lift.
   change (boundedb(Not(And (name(N.to_nat c)) g)) || false=true);now rewrite matrix.
Qed.

Lemma deny_truth (classic:h_classical) g c :
 Levels.truth (deny g c) <->
 forall rho m w t,~predicate_arithmetic_denote (slots rho c m w t) g.
Proof.
 split.
 - intros all rho m w t proof. apply (all rho t w m c).
   apply (proj2(h_classical_and classic _ _));split;[|exact proof].
   apply (name_value classic);apply eq_sym,N2Nat.id.
 - intros absent rho t w m x conj.
   apply (proj1(h_classical_and classic _ _)) in conj as [named yes].
   apply (name_value classic) in named.
   change (x=N.of_nat(N.to_nat c)) in named;rewrite N2Nat.id in named;subst x.
   exact (absent rho m w t yes).
Qed.

(** A bounded graph for truth of all named denials is impossible, without
    any computability axiom. Its arguments are a template code plus three
    existential witnesses; only well-formed templates are tested. *)
Theorem no_truth_graph (classic:h_classical) g (ok:body_ok g):
 ~ (forall h,body_ok h->
   (Levels.truth (deny h (code h)) <->
    exists m w t,predicate_arithmetic_denote (slots (fun _=>0%N) (code h) m w t) g)).
Proof.
 intro uniform;specialize(uniform g ok).
 assert (no:~Levels.truth (deny g (code g))).
 { intro truth;destruct(proj1 uniform truth)as [m [w [t yes]]].
   exact(proj1(deny_truth classic g (code g)) truth _ m w t yes). }
 apply no;apply(proj2(deny_truth classic g (code g)));intros rho m w t run.
 apply no,uniform;exists m,w,t. 
 refine (proj1(Levels.matrix_at 4 g (proj1(proj2 ok)) _ _ _) run).
 intros [|[|[|[|i]]]] small;try reflexivity;lia.
Qed.

(** Executable on every binary input, including malformed formulas. *)
Definition run_code c m w :=
 match decode c with
 | Some g=>Search.accepts (full_nat_translation m (deny g c)) w
 | None=>false
 end.

(** Only the accepting runs are represented. The witness bound is external
    to the matrix and can grow without an elementary bound in the inputs. *)
Definition represents (run:N->nat->nat->bool) g :=
 forall rho c m w, run c m w=true <->
 exists t,predicate_arithmetic_denote (slots rho c (N.of_nat m) (N.of_nat w) t) g.

Theorem own_denial (classic:h_classical) g (represented:represents run_code g):
 let phi:=deny g (code g) in
 Levels.truth phi <-> forall m w,Search.accepts (full_nat_translation m phi) w=false.
Proof.
 cbn zeta;rewrite deny_truth by exact classic.
 assert (self:forall m w,run_code (code g) m w=
   Search.accepts (full_nat_translation m (deny g (code g))) w)
   by (intros;unfold run_code;now rewrite decode_own).
 split.
 - intros none m w;destruct(Search.accepts _ _)eqn:E;[|reflexivity].
   rewrite <-self in E.
   destruct(proj1(represented (fun _=>0%N) _ m w) E)as [t trace].
   exfalso;exact(none _ _ _ t trace).
 - intros rejected rho m w t trace.
   specialize (rejected (N.to_nat m) (N.to_nat w));rewrite <-self in rejected.
   assert (found:run_code (code g) (N.to_nat m) (N.to_nat w)=true).
   { apply (proj2(represented rho _ _ _));exists t;now rewrite !N2Nat.id. }
   congruence.
Qed.

Theorem separator (classic:h_classical) g (ok:body_ok g) (represented:represents run_code g):
 let phi:=deny g (code g) in
 pi1_pred_sentenceb phi=true /\
 ground phi /\
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b)->False).
Proof.
 cbn zeta;set(phi:=deny g (code g)).
 pose proof(deny_accepted g (code g) ok) as syntax;fold phi in syntax.
 pose proof(own_denial classic g represented) as diagonal;fold phi in diagonal.
 assert (never:forall m w, Search.accepts (full_nat_translation m phi) w=false).
 { intros m w;destruct(Search.accepts _ _)eqn:found;[|reflexivity].
   assert (cert:packet phi (Cantor.to_nat(m,w))=true)
     by (unfold packet;now rewrite Cantor.cancel_of_to).
   pose proof(proj1 diagonal (packet_sound classic phi syntax _ cert) m w) as no;congruence. }
 split;[exact syntax|]. split.
 - apply(ground_truth classic phi syntax),diagonal,never.
 - intros m b value;destruct(Search.complete (full_nat_translation m phi) b value) as [w yes].
   specialize(never m w);congruence.
Qed.

(** Ground instances even have original inhabitants at each chosen rank.
    The excluded classifier instead quantifies over the diagram parameters. *)
Theorem ground_instances (classic:h_classical) g (ok:body_ok g) (represented:represents run_code g):
 let phi:=deny g (code g) in
 (forall m b k,Transfer.closed_at (DirectRFirstOrder.FirstOrder.sentence_translation
   (Specialize.instance_at k (Prefix.stage b) (full_nat_translation m phi)))) *
 (forall m b,Transfer.closed_at(Transfer.classifier phi m b)->False).
Proof.
 destruct(separator classic g ok represented) as [syntax [passes excluded]].
 split;[|exact excluded];intros m b k;apply DirectRTheorem7.Theorem7.effective_deduction.
 exact (proj1(Diagram.report k _ _ 0 0 0 nil (Nat.le_max_r _ _) ltac:(cbn;lia)) (passes m k)).
Qed.

Print Assumptions coverage_iff.
Print Assumptions decide.
Print Assumptions deny_accepted.
Print Assumptions no_truth_graph.
Print Assumptions own_denial.
Print Assumptions separator.
Print Assumptions ground_instances.
