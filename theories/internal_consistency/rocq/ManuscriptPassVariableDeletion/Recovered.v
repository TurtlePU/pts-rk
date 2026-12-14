(** Recover a surviving variable's typed certificate in a receiver whose
    width is independent of the table used for the deletion square. *)
From ManuscriptPassTelescope Require Import Survivors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram HeadFacts.
From ManuscriptPassPreservation Require VariablePremises VariableCertificate.
From ManuscriptPassLabels Require CertificateLabels PairedVariable.
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupRecovery ArithmeticContextLookupModelSyntax
  ArithmeticScopeViews ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticIndexBump.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R:=(model W R (Succ W)). Local Abbreviation row W R:=(fact R (Succ W)).
Local Abbreviation completion:=ArithmeticContextLookupModelSyntax.completion_limit.

Theorem lookup G B S W R H T n D i U (base:derives G (raw B S)) (dest:derives G (raw W R))
  (donor:derives G (raw H T)) (room:derives G (Le (completion B) W))
  (tel:derives G (row B S Context [n;D])) (within:derives G (Le (Succ i) n))
  (given:derives G (row H T Lookup [D;i;U])) : derives G (row W R Lookup [D;i;U]).
Proof.
  eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G H W)| |].
  - exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (here _ _) (under _ _ _ donor) (under _ _ _ dest) (under _ _ _ given)).
  - eapply ArithmeticContextLookupRecovery.recover;[apply under,base|apply under,dest|apply under,donor|
      apply under,room|apply ArithmeticCallBounds.forget_successor,here|apply under,tel|apply under,within|apply under,given].
Qed.

Theorem paired G e k C D u i j h U B S W R TV TH LV LH n E g idx b
  (bank:banks G e) (mapping:derives G (mapped e k C D u))
  (old:derives G (rows e 0 Lookup [C;i;h])) (sub:derives G (rows e 10 Substitute [k;u;h;U]))
  (bump:derives G (ArithmeticIndexBump.bump k j i))
  (base:derives G (raw B S)) (dest:derives G (raw W R)) (price:derives G (Le (completion B) W))
  (context:derives G (row B S Context [n;D])) (scope:derives G (row W R Scope [n;var idx]))
  (written:derives G (row W R Natural [idx;j])) (grade:derives G (HeadFacts.lookup TV TH E j g))
  (six:derives G (TypingProgram.model TV R (Succ W) TH)) (marks:derives G (CertificateLabels.model LV LH))
  (wf:derives G (VariablePremises.wf TV TH n D E)) (room:derives G (VariableCertificate.room TV W n D E g b))
  (mark_room:derives G (Le (Workspace.price b) LV)) :
  derives G (CertificateLabels.paired LV LH TV TH n D E (VariablePremises.proof_of idx) (var idx) (var idx) U g).
Proof.
  pose (large:=Survivors.use _ _ _ _ _ _ _ _ _ _ bank mapping bump old sub).
  pose (fits:=ArithmeticScopeViews.variable_bound _ _ _ _ _ _ dest scope written).
  pose (small:=lookup _ _ _ _ _ _ _ _ _ _ _ base dest (model_at bank 10 ltac:(simpl;tauto)) price context fits large).
  apply and_intro.
  - exact (VariableCertificate.construct _ _ _ _ _ _ _ _ _ _ _ _ _ six room wf grade written small).
  - exact (PairedVariable.mark_variable _ _ _ _ _ marks (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 written)
      (and_left _ _ _ room)) mark_room).
Qed.
Print Assumptions lookup.
Print Assumptions paired.

From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks.
Lemma price G B : derives G (Le (completion B) (ArithmeticTermTowerBounds.iterate 76 B)).
Proof.
  pose proof (ArithmeticTermTowerBounds.expression_bound (completion (Var 0)) G (fun _=>B) B (fun _=>reflexive _ _)) as h.
  rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst in h;exact h.
Qed.
Definition sentence :=
  let B:=Var 9 in let S:=Var 8 in let W:=Var 7 in let R:=Var 6 in let H:=Var 5 in let T:=Var 4 in
  let n:=Var 3 in let D:=Var 2 in let i:=Var 1 in let U:=Var 0 in
  ArithmeticQuantifierBlocks.alls 10 (Imp (raw B S) (Imp (raw W R) (Imp (raw H T)
    (Imp (Le (ArithmeticTermTowerBounds.iterate 76 B) W) (Imp (row B S Context [n;D])
    (Imp (Le (Succ i) n) (Imp (row H T Lookup [D;i;U]) (row W R Lookup [D;i;U])))))))).
Theorem uniform : derives [] sentence.
Proof.
  do 10 apply all_intro;do 7 apply imp_intro.
  eapply (lookup _ (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
    [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|
     eapply transitive;[apply price|do 3 apply under;apply here]|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Print Assumptions uniform.
