(** Join a processed application to its physical beta output. A signed
    path between two processed redexes also joins their actual contracta,
    including when both the body and the operand changed. *)
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallSyntax
  ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation dummy := TypingProgram.dummy.
Local Abbreviation red := (SignedRows.redex dummy).
Local Abbreviation beta b u := (unary EReduce (SignedRows.contraction dummy b u)).
Local Abbreviation sc W R n t := (fact R (Succ W) Scope [n;t]).
Local Abbreviation sub W R u b x := (fact R (Succ W) Substitute [Zero;u;b;x]).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).

(** Registers are n, left body, left operand, left contractum, right
    body, right operand, right contractum, middle proof and path source. *)
Inductive write := beta_left | beta_right | reverse_left | enter | exit_both | append_right.
Definition charge (k : write) (a : nat -> term) :=
  let s:=a 1 in let u:=a 2 in let x:=a 3 in let t:=a 4 in let v:=a 5 in let y:=a 6 in
  let p:=a 7 in let back:=unary ESym (beta s u) in
  match k with
  | beta_left => SignedRows.beta_cost (a 0) dummy s u x
  | beta_right => SignedRows.beta_cost (a 0) dummy t v y
  | reverse_left => SignedRows.price [a 0;beta s u;red s u;x]
  | enter => SignedRows.price [a 0;back;p;x;red s u;red t v]
  | exit_both => SignedRows.price [a 0;binary ETrans back p;beta t v;x;red t v;y]
  | append_right => SignedRows.price [a 0;p;beta t v;a 8;red t v;y]
  end.
Definition limit := ArithmeticTermTowerBounds.iterate 640.

Local Lemma price_sub xs f : subst_term f (SignedRows.price xs) =
  SignedRows.price (map (subst_term f) xs).
Proof. unfold SignedRows.price,SignedRows.seed,Workspace.price;
  rewrite ArithmeticTermTowerBounds.iterate_subst,TypingRows.codes_sub; reflexivity. Qed.
Local Lemma contraction_sub s u f : subst_term f (SignedRows.contraction dummy s u) =
  SignedRows.contraction dummy (subst_term f s) (subst_term f u).
Proof. unfold SignedRows.contraction; rewrite ArithmeticTypedVariable.unary_subst,
  !ArithmeticCallSyntax.pair_subst; reflexivity. Qed.
Local Lemma red_sub s u f : subst_term f (red s u) = red (subst_term f s) (subst_term f u).
Proof. unfold SignedRows.redex; rewrite !ArithmeticContextInsertionSyntax.binary_subst; reflexivity. Qed.
Local Opaque SignedRows.price SignedRows.redex SignedRows.contraction unary binary.
Lemma paid G k a b (fit : Workspace.small G a b) :
  derives G (Le (charge k a) (limit b)).
Proof.
  assert (inst : subst_term a (charge k Var) = charge k a).
  { destruct k; unfold charge,SignedRows.beta_cost; cbn [subst_term];
    rewrite !price_sub; cbn [map]; repeat first [rewrite ArithmeticTypedVariable.unary_subst|
      rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite contraction_sub|rewrite red_sub]; reflexivity. }
  rewrite <- inst. eapply transitive.
  - exact (ArithmeticTermTowerBounds.expression_bound (charge k Var) G a b fit).
  - apply ArithmeticTermTowerBounds.height_monotone; destruct k; vm_compute; lia.
Qed.

Definition finish_code b u p := binary ETrans p (beta b u).
Theorem finish G V H W R n z t v y p B (M : derives G (six V H W R))
  (room : derives G (Le (limit B) V))
  (small : Workspace.small G (SignedRows.regs [n;Zero;Zero;Zero;t;v;y;p;z]) B)
  (ann : derives G (sc W R n dummy)) (body : derives G (sc W R (Succ n) t))
  (arg : derives G (sc W R n v)) (actual : derives G (sub W R v t y))
  (path : derives G (SignedRows.row V H n p z (red t v))) :
  derives G (SignedRows.row V H n (finish_code t v p) z y).
Proof.
  pose (fund := fun k => transitive G _ _ _ (paid G k _ B small) room).
  pose (last := SignedRows.beta G V R _ H n dummy t v y M ann body arg actual (fund beta_right)).
  exact (SignedRows.join G V R _ H n _ _ _ _ _ M path last (fund append_right)).
Qed.

Definition both_code s u t v p :=
  finish_code t v (binary ETrans (unary ESym (beta s u)) p).
Theorem both G V H W R n s u x t v y p B (M : derives G (six V H W R))
  (room : derives G (Le (limit B) V))
  (small : Workspace.small G (SignedRows.regs [n;s;u;x;t;v;y;p;Zero]) B)
  (ann : derives G (sc W R n dummy))
  (ls : derives G (sc W R (Succ n) s)) (lu : derives G (sc W R n u))
  (rs : derives G (sc W R (Succ n) t)) (rv : derives G (sc W R n v))
  (left : derives G (sub W R u s x)) (right : derives G (sub W R v t y))
  (middle : derives G (SignedRows.row V H n p (red s u) (red t v))) :
  derives G (SignedRows.row V H n (both_code s u t v p) x y).
Proof.
  pose (fund := fun k => transitive G _ _ _ (paid G k _ B small) room).
  pose (l := SignedRows.beta G V R _ H n dummy s u x M ann ls lu left (fund beta_left)).
  pose (r := SignedRows.beta G V R _ H n dummy t v y M ann rs rv right (fund beta_right)).
  pose (back := SignedRows.reverse G V R _ H n _ _ _ M l (fund reverse_left)).
  pose (prefix := SignedRows.join G V R _ H n _ _ _ _ _ M back middle (fund enter)).
  exact (SignedRows.join G V R _ H n _ _ _ _ _ M prefix r (fund exit_both)).
Qed.
Print Assumptions both.
