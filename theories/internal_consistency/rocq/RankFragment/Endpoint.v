(** Original Hw certificates, including any number of Gen lines, and the
    mixed arithmetic interpretation on the same menu for the whole family. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert ProofCode.
From Robinson Require Import FiniteFold.
From Uniform Require Language.
From UniformLogic Require Branch.
From ClosedCut Require Stopped Finite.
From ModelChoice Require Virtual Selected.
From TableHierarchy Require Language.
From ModelPacking Require Registers.
From SelectedModel Require Certificate.
From ModelQuery Require World.
From Algebraic Require Selection Domain Lines Complete.
From RankPrefix Require Bank Bounded Sentences.
From RankFragment Require Import Reading Reference Binder Fragment.
From RankFragment Require Syntax.
Import FirstOrder FunctionalSyntax ListNotations.
Module T:=Hw.Theories.
Fixpoint close k p:=match k with 0=>p|S j=>H.All(close j p)end.
Fixpoint generalize k (ds:Hilbert.proof_data T.axiom_tag)p:=match k with
 |0=>ds|S j=>Hilbert.gen_certificate(generalize j ds p)(close j p)end.
Lemma checked_gen T' k ds p (ok:T.check_proof T' ds p=true):T.check_proof T'(generalize k ds p)(close k p)=true.
Proof. induction k;[exact ok|apply Hilbert.check_gen,IHk]. Qed.
Definition label a p:=T.HSep a p.
Definition lines k a p:=let q:=T.separation_formula a p in generalize k(Hilbert.ax_certificate(label a p)q)q.
Theorem accepted T' k a t (lang:T'=T.TH \/ T'=T.THFinite):
 let p:=Bounded.formula_of t in let b:=Bounded.term_of a in
 let q:=close k(T.separation_formula b p)in
 T.check_proof T'(lines k b p)q=true /\
 ProofCode.check_code_for T' q(ProofCode.encode_packet_code(ProofCode.Packet T' q(lines k b p)))=true.
Proof. cbn zeta;assert(ok:T.check_proof T' (lines k(Bounded.term_of a)(Bounded.formula_of t))
 (close k(T.separation_formula(Bounded.term_of a)(Bounded.formula_of t)))=true)
 by(apply checked_gen,Hilbert.check_ax,Syntax.ax_checked,lang).
 split;[exact ok|rewrite ProofCode.check_code_encode;exact ok]. Qed.
Definition all_assignments menu p:=forall n G (v:nat->name n),derives G(Virtual.closed Stopped.law)->
 valid G menu v->derives G(at_name menu v p).
Lemma gen menu p (old:all_assignments menu p):all_assignments menu(H.All p).
Proof. intros n G v cl args;apply Binder.introduce;intros m J f inc x nm;apply old.
 - exact(Stabilizer.closed_move _ _ _ _ _ inc cl).
 - intros [|i];[exact nm|apply(Binder.same_name _ G J f inc _ (args i))].
Qed.
Lemma many menu k p (old:all_assignments menu p):all_assignments menu(close k p).
Proof. induction k;[exact old|apply gen,IHk]. Qed.
Definition sentence menu p:formula 0:=Sentences.read_named menu Uniform.Language.empty(L.translate 0 L.origin p).
Definition mixed menu p:=Branch.choose(Virtual.stopped Stopped.law)
 (@Finite.assertion 0 (Registers.later(TableHierarchy.Language.sentence p)))(sentence menu p).
Lemma join menu cert p (ok:T.check_proof T.THFinite cert p=true)(live:all_assignments menu p):
 derives [] (mixed menu p).
Proof. apply conjunction_intro.
 - apply Finite.publish;intros n G b xs report.
   rewrite(Registers.formula_at _ n _ (Certificate.table xs)(fun _=>eq_refl)).
   pose(w:=Algebraic.Domain.world G xs).
   pose(pr:=Lines.replay (T.axiom_formula T.THFinite) w cert p
   (fun t q used ax=>Complete.axioms n G b xs report t q ax) ok).
   apply(pr w (World.id w)(Certificate.table xs)80(fun _=>0));[repeat split;reflexivity|lia|].
   intro i;exact(Algebraic.Domain.default G b xs report 0).
 - apply implication_intro;pose(G:=[neg(@Virtual.stopped Stopped.law 0)]).
   assert(cl:derives G(Virtual.closed Stopped.law)).
   { exact(implication_elim _ _ _ _ (conjunction_right _ _ _ _ (Virtual.split_exact Stopped.law G))(here_rule _ _)). }
   unfold sentence;rewrite (Reading.literal menu p _ _ _ (fun _=>(zero,zero)));[apply live;[exact cl|intro;exact(Bank.standard G menu 0 cl)]|
     intro;split;exact I|intro;reflexivity].
Qed.
Theorem from_family ts t a k (listed:In t ts):
 derives [] (mixed(menu ts)(close k(T.separation_formula(Bounded.term_of a)(Bounded.formula_of t)))).
Proof. apply(join _ (lines k(Bounded.term_of a)(Bounded.formula_of t)));
 [exact(proj1(accepted T.THFinite k a t(or_intror eq_refl)))|apply many;intros n G v cl args;apply separation;assumption]. Qed.
Theorem checked_family ps p a k(listed:In p ps)(bounded:T.delta0b T.TH p=true)(term_ok:T.term_wf T.TH a=true):
 derives [] (mixed(menu(map Syntax.test ps))(close k(T.separation_formula a p))).
Proof. rewrite <-(Syntax.parse p bounded);rewrite <-(Syntax.term_exact a term_ok);
 apply from_family,in_map,listed. Qed.
Print Assumptions accepted.
Print Assumptions checked_family.
