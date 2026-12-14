(** The computed application supplies the five child typings and the four
    bounded substitution histories to the next return link. Keep the
    actual argument, result and computed classifier, and the finite
    source model chosen by the application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedIntermediate
 ArithmeticCapturedSourceApplication ArithmeticCapturedDependentApplication ArithmeticGuardedReturnOccurrence ArithmeticGuardedMixedChain ArithmeticGuardedMixedCharge
 ArithmeticNeutralLiteralEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Module ArithmeticGuardedCapturedStream.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation link:=ArithmeticGuardedMixedChain.link. Local Abbreviation count:=ArithmeticGuardedMixedCharge.count.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation act:=ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.ren.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation lam:=(binary TLam).
Local Abbreviation room:=ArithmeticCapturedIntermediate.room. Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cap v:=it 3669 v.
Lemma cap_ren v f:rn f (cap v)=cap (rn f v).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Definition evidence G k l i j (e:link G k l i j) n D V u z limit:=
 let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e in let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e in
 And (Eq (s 0) n) (And (Eq (s 1) D) (And (Eq (s 2) V) (And (Eq (s 5) u) (And (Eq (s 6) z)
   (And (Le (syntax_bound Q) limit) (And (Le (normal_bound Q) limit)
   (And (Le (syntax_table Q) limit) (Le (normal_table Q) limit)))))))).
Definition continuation G k i n D V u z limit X:=forall J f,mv G J f->forall mark j
 (e:link J (rn f k)(count mark (rn f k))(rn f i) j),
 derives J (evidence _ _ _ _ _ e (rn f n)(rn f D)(rn f V)(rn f u)(rn f z)(rn f limit))->derives J (rename_formula f X).
Definition raise_cont G J f k i n D V u z limit X (m:mv G J f) (go:continuation G k i n D V u z limit X):
 continuation J (rn f k)(rn f i)(rn f n)(rn f D)(rn f V)(rn f u)(rn f z)(rn f limit)(rename_formula f X).
Proof.
 intros C g move. pose proof (go C (fun i=>g(f i)) (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move)) as pr.
 repeat rewrite ArithmeticEquality.rename_term_comp;rewrite ArithmeticDomainSyntax.rename_formula_comp;exact pr.
Defined.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Section Rows.
Context (G:list formula) (P Q Z:parameters) (s:nat->term) (oldbody raw h classifier d k v arg u z aa bb ca av cb bv b x1 h1 y1 d1 ann t:term).
Let next:=slots (s 0)(s 1) arg aa bb u z ca av cb bv.
Definition at_row X (place:room G P Q Z v) (first:derives G (row P s oldbody raw h classifier d))
 (head_typed:derives G (ty P (s 0)(s 1)(s 5)(s 6))) (five:derives G (kids Q (s 0)(s 1)(s 5) arg aa bb z ca cb))
 (head_shape:derives G (Eq (s 5)(lam aa b))) (returned:derives G (Eq u (lam ann t)))
 (later:derives G (row Q next b x1 h1 y1 d1)) (go:continuation G k (s 10)(s 0)(s 1) arg u z (cap v) X):derives G X.
Proof.
 eapply (ArithmeticGuardedReturnOccurrence.locate G P Q s oldbody raw h classifier d arg aa bb u z ca av cb bv aa b x1 h1 y1 d1
   first (ArithmeticCapturedIntermediate.model _ _ _ _ _ place) (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ place)
   head_typed five head_shape ltac:(field later) ltac:(field later) ltac:(field later) ltac:(field later) ltac:(field later) k ann t returned).
 intros J f mark move L. pose (e:=ArithmeticGuardedReturnOccurrence.edge _ _ _ _ _ _ _ _ _ _ _ _ L).
 eapply (go J f move mark (rn f bv) e);unfold evidence,e.
 rewrite (ArithmeticGuardedReturnOccurrence.edge_model _ _ _ _ _ _ _ _ _ _ _ _ L).
 repeat rewrite (ArithmeticGuardedReturnOccurrence.edge_slots _ _ _ _ _ _ _ _ _ _ _ _ L).
 repeat first [apply eq_reflexivity|exact (move _ (ArithmeticCapturedIntermediate.syntax_bound_paid _ _ _ _ _ place))|
 exact (move _ (ArithmeticCapturedIntermediate.normal_bound_paid _ _ _ _ _ place))|
 exact (move _ (ArithmeticCapturedIntermediate.storage_room _ _ _ _ _ place 0))|exact (move _ (ArithmeticCapturedIntermediate.storage_room _ _ _ _ _ place 1))|apply and_intro].
Defined.
End Rows.
Lemma row_slots Q s t b x h y d (same:forall i,s i=t i):row Q s b x h y d=row Q t b x h y d.
Proof. unfold row;repeat rewrite same;reflexivity. Qed.
Section Receipt.
Context (G:list formula) (P Q Z:parameters) (s:nat->term) (oldbody raw h classifier d k v arg u z aa bb ca av cb bv b ann t:term).
Let next:=slots (s 0)(s 1) arg aa bb u z ca av cb bv.
Definition receipt X (place:room G P Q Z v) (first:derives G (row P s oldbody raw h classifier d))
 (head_typed:derives G (ty P (s 0)(s 1)(s 5)(s 6))) (five:derives G (kids Q (s 0)(s 1)(s 5) arg aa bb z ca cb))
 (head_shape:derives G (Eq (s 5)(lam aa b))) (returned:derives G (Eq u (lam ann t)))
 (later:derives G (ArithmeticCapturedLowerEntry.bounded_rows Q v next b)) (go:continuation G k (s 10)(s 0)(s 1) arg u z (cap v) X):derives G X.
Proof.
 eapply (ArithmeticCapturedDependentApplication.open_rows _ _ _ _ _ _ later);intros J f x1 h1 y1 d1 move saved.
 pose proof (move _ first) as previous;rewrite ArithmeticCapturedLowerEntry.row_ren in previous.
 pose proof (move _ head_typed) as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in op.
 pose proof (move _ five) as children;rewrite ArithmeticCapturedSourceApplication.kids_ren in children.
 pose proof (move _ head_shape) as call;cbn [rename_formula] in call;rewrite ArithmeticBinaryConstructors.binary_rename in call.
 pose proof (move _ returned) as seen;cbn [rename_formula] in seen;rewrite ArithmeticBinaryConstructors.binary_rename in seen.
 pose proof (raise_cont _ _ _ _ _ _ _ _ _ _ _ _ move go) as keep;rewrite cap_ren in keep.
 eapply (at_row J (rename_parameters f P)(rename_parameters f Q)(rename_parameters f Z)(act f s) (rn f oldbody)(rn f raw)(rn f h)(rn f classifier)(rn f d)
 (rn f k)(rn f v)(rn f arg)(rn f u)(rn f z)(rn f aa)(rn f bb)(rn f ca)(rn f av)(rn f cb)(rn f bv)(rn f b) x1 h1 y1 d1 (rn f ann)(rn f t)).
 - exact (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ move place).
 - exact previous.
 - exact op.
 - exact children.
 - exact call.
 - exact seen.
 - eapply (eq_rect _ (derives J) saved);apply row_slots;intro i;apply ArithmeticCapturedSourceApplication.slots_moved.
 - exact keep.
Defined.
End Receipt.
Definition from_application G P Z s oldbody raw h classifier d k v arg u z grade ann t X
 (first:derives G (row P s oldbody raw h classifier d)) (head_typed:derives G (ty P (s 0)(s 1)(s 5)(s 6)))
 (returned:derives G (Eq u (lam ann t))) (go:continuation G k (s 10)(s 0)(s 1) arg u z (cap v) X):
 ArithmeticCapturedSourceApplication.detailed G P Z v (s 0)(s 1)(s 5) arg u z grade X.
Proof.
 intros J f Q aa bb ca av cb bv b move place grade0 call five saved.
 pose proof (move _ first) as previous;rewrite ArithmeticCapturedLowerEntry.row_ren in previous.
 pose proof (move _ head_typed) as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in op.
 pose proof (move _ returned) as seen;cbn [rename_formula] in seen;rewrite ArithmeticBinaryConstructors.binary_rename in seen.
 pose proof (raise_cont _ _ _ _ _ _ _ _ _ _ _ _ move go) as keep;rewrite cap_ren in keep.
 eapply (receipt J (rename_parameters f P) Q (rename_parameters f Z) (act f s) (rn f oldbody)(rn f raw)(rn f h)(rn f classifier)(rn f d)
 (rn f k)(rn f v)(rn f arg)(rn f u)(rn f z) aa bb ca av cb bv b (rn f ann)(rn f t));
 [exact place|exact previous|exact op|exact five|exact call|exact seen|exact saved|exact keep].
Defined.
End ArithmeticGuardedCapturedStream.
Print Assumptions ArithmeticGuardedCapturedStream.at_row.
Print Assumptions ArithmeticGuardedCapturedStream.from_application.
