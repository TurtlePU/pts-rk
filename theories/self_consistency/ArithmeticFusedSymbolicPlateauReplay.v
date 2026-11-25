(** At a literal equal-grade return, the earlier source terms and the
    transformed body of the returned abstraction are related by a lifted
    substitution and two original ReadN rows. Both certificates descend. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedPairedBinders
 ArithmeticCapturedBinderRows ArithmeticCapturedBinderRead ArithmeticCapturedContractumReadback ArithmeticGuardedPlateauChildren
 ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticParallelPassBounds.
Module ArithmeticFusedSymbolicPlateauReplay.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation low:=ArithmeticTypingRowDescent.result.
Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation history:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation record_pair:=ArithmeticCapturedPairedBinders.pair.
Local Ltac fields H:=first [exact H|let a:=constr:(and_left _ _ _ H) in fields a|let a:=constr:(and_right _ _ _ H) in fields a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition place Q j n D A b C db:=And (low false Q j (key (Succ n)(ext D A)b C))
 (low false Q j (key (Succ n)(ext D A)C (sort db))).
Lemma place_ren Q j n D A b C db f:rename_formula f (place Q j n D A b C db)=
 place (rename_parameters f Q)(rn f j)(rn f n)(rn f D)(rn f A)(rn f b)(rn f C)(rn f db).
Proof. unfold place;cbn [rename_formula];rewrite !ArithmeticTypingRowDescent.result_ren,!ArithmeticGuardedPlateauDescent.key_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Record replay G Q n k arg body cls u z name result h j (p q:nat->term):=Replay {
 output_domain:derives G (Eq (p 5) name);
 output_type:derives G (Eq z (pi name (q 6)));
 shifted:derives G (ArithmeticCapturedBinderRows.row Q (Succ n)(Succ k)(p 0) body (p 2)(p 4) result);
 classifier:derives G (history Q (Succ n)(Succ k)(p 0) cls (q 2)(q 4)(q 6));
 term_clock:derives G (Le (Succ(p 4)) h); classifier_clock:derives G (Le (Succ(q 4)) j);
 lift_call:derives G (ArithmeticCheckerFacts.fact (syntax_table Q)(Succ(syntax_bound Q)) Shift (Zero::arg::p 0::nil));
 operator:derives G (Eq u (lam name result))}.
Definition extract G Q n k arg A body cls x h u y j z name result p q
 (all:derives G (record_pair Q n k arg A body cls x h u y j z p q))(returned:derives G (Eq u (lam name result))):
 replay G Q n k arg body cls u z name result h j p q.
Proof.
 pose (lhs:=and_left _ _ _ all). pose (rhs:=and_left _ _ _ (and_right _ _ _ all)).
 pose (agree:=and_right _ _ _ (and_right _ _ _ all)).
 assert (head:derives G (Eq (lam (p 5)(p 6)) (lam name result))) by
 (eapply transitivity;[apply symmetry;exact (and_left _ _ _ (and_right _ _ _ lhs))|exact returned]).
 pose (ea:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ head).
 pose (eb:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ head).
 assert (left:derives G (history Q (Succ n)(Succ k)(p 0) body (p 2)(p 4)(p 6))) by fields lhs.
 assert (right:derives G (history Q (Succ n)(Succ k)(q 0) cls (q 2)(q 4)(q 6))) by fields rhs.
 constructor.
 - exact ea.
 - eapply transitivity;[exact (and_left _ _ _ (and_right _ _ _ rhs))|].
   apply ArithmeticBinaryConstructors.binary_equal;[eapply transitivity;[apply symmetry;exact (and_right _ _ _ (and_right _ _ _ agree))|exact ea]|apply eq_reflexivity].
 - apply and_intro;[exact (and_left _ _ _ left)|]. eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ left)];eqs.
 - apply and_intro;[|exact (and_right _ _ _ right)]. eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ right)].
   assert (e:derives G (Eq (q 0)(p 0))) by (apply symmetry;exact (and_left _ _ _ agree));eqs.
 - eapply and_right;eapply ArithmeticCapturedBinderRows.scripts with (lam:=true)(dh:=p 3);fields lhs.
 - eapply and_right;eapply ArithmeticCapturedBinderRows.scripts with (lam:=false)(dh:=q 3);fields rhs.
 - fields lhs.
 - exact returned.
Defined.
Definition at_earlier G Q (s:nat->term) t x h y j stamp ann b A B a db cert table last name result X
 (mq:derives G (conditions Q))(r:derives G (row Q s t x h y j))
 (lit:derives G (Eq t (lam ann b)))(out:derives G (Eq (s 5)(lam name result)))
 (siblings:ArithmeticGuardedPlateauChildren.siblings G Q stamp (Succ(s 0))(ext(s 1)(s 3)) ann b (s 4) table last A B a db cert)
 (use:forall J f p q,mv G J f->
 derives J (place (rename_parameters f Q)(rn f stamp)(Succ(rn f(s 0)))(ext(rn f(s 1))(rn f(s 3)))
   (rn f A)(rn f b)(rn f B)(rn f db))->
 replay J (rename_parameters f Q)(rn f(s 0)) Zero (rn f(s 2))(rn f b)(rn f B)(rn f(s 5))(rn f(s 6))
   (rn f name)(rn f result)(rn f h)(rn f j)p q->derives J (rename_formula f X)):derives G X.
Proof.
 pose (early:=ArithmeticGuardedPlateauDescent.earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ siblings).
 pose (ct:=ArithmeticGuardedPlateauChildren.classification _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ siblings).
 assert (t0:derives G (ty Q (Succ(s 0))(ext(s 1)(s 3)) t (pi A B))).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r))))].
   assert (e:derives G (Eq (s 4)(pi A B))) by (apply symmetry;exact ct);eqs. }
 pose (body0:=ArithmeticCapturedContractumReadback.body_typed _ _ _ _ t A B ann b mq
 (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))) t0 lit).
 assert (literal:derives G (Eq t (lam A b))) by (eapply transitivity;[exact lit|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ body0)|apply eq_reflexivity]]).
 eapply (ArithmeticCapturedPairedBinders.project G Q (s 0) Zero (s 2) t (s 4) A b B x h (s 5) y j (s 6) X mq literal (symmetry _ _ _ ct));[fields r|fields r|].
 intros J f p q move pair. pose proof (move _ out) as re;cbn [rename_formula] in re;rewrite ArithmeticBinaryConstructors.binary_rename in re.
 eapply (use J f p q move).
 - pose proof (move _ (early:derives G (place Q stamp (Succ(s 0))(ext(s 1)(s 3)) A b B db))) as step.
   rewrite place_ren in step;cbn [rename_term] in step;rewrite ArithmeticBinaryConstructors.binary_rename in step;exact step.
 - exact (extract _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pair re).
Defined.
End ArithmeticFusedSymbolicPlateauReplay.
Print Assumptions ArithmeticFusedSymbolicPlateauReplay.at_earlier.
