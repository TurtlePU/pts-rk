(** Prepare the shifted operand once at each binder from the same original
    donor. The two recursive observations are read at their physical keys. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticIndexBump.
From ManuscriptFullCutSyntax Require Observed Bank Nodes Advance.
From ManuscriptShiftNodes Require Edges Space Node.
From ManuscriptShiftSchema Require Models.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Case Children Tables Point Schema.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition retained G op (a b:env) k:Type:=match op with
 |sort_case|product_case|lambda_case=>Edges.ranks G op a b
 |variable_case=>derives G(ArithmeticIndexBump.bump k(b 5)(a 5))|_=>unit end.
Lemma rank G op a b k (r:retained G op a b k):Nodes.ranks G op a b.
Proof. destruct op;first[exact tt|exact r]. Qed.
Theorem binder G e op a b ps qs k full marks u n x xm y ym
 (kind:{op=product_case}+{op=lambda_case})(D:Case.facts G e op a b ps qs)
 (p:Children.input G e a k full marks u n)(price:le G(Workspace.price(e 1))(e 5))
 (left:derives G(Schema.tag e true(Node.key op a ps)x xm))(right:derives G(Schema.tag e false(Node.key op b qs)y ym))
 (rs:Nodes.ranks G op a b):derives G(Schema.cut e k u x y).
Proof.
 pose(M:=Tables.weak _ _(Case.tabs D)).
 pose(paid:=transitive _ _ _ _ (Space.raw_room _ (e 1)(e 5))(Models.room _ _ M)).
 pose(next:=Advance.from_donor G(e 1)(e 2)(e 21)(e 5)(e 6)(e 23)(e 24)(e 25)(e 26)
 (e 9)(e 12)(e 13)(e 16)(e 14)n full marks(a 0) k u
 (Case.src D)(Models.original _ _ M)(Case.dst D)(Models.graph _ _ M)(Tables.raw _ _(Case.tabs D))
 price paid(Tables.room _ _(Case.tabs D))(Case.tree D)(Children.base p)(Children.donor p)(Children.level p)(Children.lifted p)).
 eapply(Advance.read _ _ _ _ _ _ _ _ _ _ next);intros J f m v fit step off;unfold Schema.cut;rewrite fact_rename.
 pose(actual:=Case.move _ _ _ _ _ _ _ _ _ m D).
 pose(arg:=Children.input_move _ _ _ _ _ _ _ _ _ _ m p).
 pose(l:=Observed.row_move G J f(e 1)(e 21)op a ps x xm m left).
 pose(r:=Observed.row_move G J f(e 5)(e 22)op b qs y ym m right).
 eapply(Case.write _ _ _ _ _ _ _ _ _ _ _ v _ _ _ _ _ actual arg l r
  (Observed.rank_move _ _ _ _ _ _ m rs)).
 destruct kind as [q|q];subst op;exact((step,off),transitive _ _ _ _ fit(Space.numeric J _ _)).
Qed.
Theorem run G e op a b ps qs w (D:Case.facts G e op a b ps qs)
 (room:le G(Workspace.price(e 1))(e 5))(r:retained G op a b(w 8))
 (fit:ManuscriptFullCutObserver.Schema.fits G e w)(query:derives G(Point.query e op a b ps qs w)):
 derives G(ManuscriptFullCutObserver.Schema.output e w).
Proof.
 pose(p:=Point.decode _ _ _ _ _ _ _ _ fit query).
 pose(l:=Point.old_tag _ _ _ _ _ _ _ _ query). pose(h:=Point.new_tag _ _ _ _ _ _ _ _ query).
 destruct op;first[solve[eapply(binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (left eq_refl)D p room l h r)]|
 solve[eapply(binder _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (right eq_refl)D p room l h tt)]|
 eapply(Case.write _ _ _ _ _ _ _ _ _ _ _ Zero _ _ _ _ _ D p l h);first[exact r|exact tt]].
Qed.
Print Assumptions binder.
Print Assumptions run.
