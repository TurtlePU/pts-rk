From PTSrk Require Import Syntax Context Typing Ranks Preservation DefEq AbstractRewriting.
From PTSrk.Combinatory Require Import ContextualHilbert.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Decoration Families Abstraction Brackets Representation Proposal Search.

Theorem compile {n Γ M} (d : @Decoration.tree n Γ M) :
  wf Γ -> Families.environment Γ -> Families.rich Γ M.
Proof.
  induction d as [n Γ r|n Γ i|n Γ D E a b td te dd ihd de ihe|
    n Γ D m a td dd ihd dm ihm|n Γ D E f x a b td te tf tx dd ihd de ihe df ihf dx ihx];
    intros ctx env.
  - apply Families.universe.
  - apply Families.variable.
  - pose (rd := ihd ctx env).
    pose (re := ihe (wf_cons a ctx td) (Families.extend D env rd)).
    exact (Abstraction.product ctx env td te rd (Abstraction.bracket ctx env td rd re)).
  - pose (rd := ihd ctx env).
    exact (Abstraction.bracket ctx env td rd (ihm (wf_cons a ctx td) (Families.extend D env rd))).
  - pose (rd := ihd ctx env).
    pose (re := ihe (wf_cons a ctx td) (Families.extend D env rd)).
    exact (Families.call Γ a b td ltac:(reflexivity) td te tf tx rd
      (Abstraction.bracket ctx env td rd re) (ihf ctx env) (ihx ctx env)).
Qed.

Lemma context_programs {n} {Γ : Ctx nat n} (ctx : wf Γ) :
  Decoration.covered Γ /\ Families.environment Γ.
Proof.
  induction ctx as [|n Γ A a ctx ih da].
  - split; intros i; inversion i.
  - destruct ih as [slots env]. destruct (Decoration.cover da ctx slots) as [[d _]].
    exact (conj (Decoration.extend_covered slots d) (Families.extend A env (compile d ctx env))).
Qed.

Lemma both {n Γ M A} (ctx : wf Γ) (d : @typ nat RankSorts n Γ M A) :
  Representation.represented Γ M /\ Representation.represented Γ A.
Proof.
  destruct (context_programs ctx) as [slots env].
  destruct (Decoration.cover d ctx slots) as [[m t]].
  split; apply Families.erase; eauto using compile.
Qed.

Theorem application_case : Brackets.application_case.
Proof.
  intros n Γ A a f x B C domain fn arg _ _.
  pose (dA := ContextualHilbert.derivation_sound domain).
  exact (proj1 (both (ContextualHilbert.derivation_wf domain)
    (typ_λ a dA (typ_app B fn arg)))).
Qed.

Definition producer : Search.producer :=
  fun M A d => match Proposal.checked M A with
    | Some p => p
    | None => Representation.from_subjects M A d (proj1 (both wf_empty d)) (proj2 (both wf_empty d))
    end.

Theorem read_produced {M A} (d : @typ nat RankSorts 0 ε M A) :
  Ground.read (Some (Search.at_judgment M A)) (proj1_sig (producer M A d)) = Some (M,A).
Proof. exact (proj2_sig (producer M A d)). Qed.

Print Assumptions compile.
Print Assumptions both.
Print Assumptions application_case.
Print Assumptions producer.
Print Assumptions read_produced.
