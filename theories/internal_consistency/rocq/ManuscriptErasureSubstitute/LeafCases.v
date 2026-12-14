(** Both Code leaves at the source depth, including the variable at the
    substitution cutoff and the two dummy fields of the universe tuple. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticArgumentPruning.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry Services RawWrites Donor Children Answer AnswerViews.
From ManuscriptErasureSubstitute Require Links Universe VariableAnswer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition variable D G e n k u w a i z (F:derives G(frame e))(arg:operand D G e n k u w)
 (src:derives G(erases(e 1)(e 2)(Succ n)(var a)(var a)))
 (full:derives G(sub(e 3)(e 4)k u(var a)z))(digit:derives G(original(e 3)(e 4)Natural[a;i]))
 (grade:derives G(Le i n)):derives G(result(e 10)(e 11)(e 12)(e 13)n k w(var a)z).
Proof.
 eapply(canon _ _ _ _ _ _ _ _ _ _ F(current arg)(cut arg)src).
 pose(large:=transitive _ _ _ _ (get _ _ raw_total F)(grow G e 2 6 ltac:(lia)F)).
 exact(VariableAnswer.variable G(e 22)(e 23)(e 20)(e 21)(e 12)(e 13)n k u w a i z (get _ _ seed_raw F)
   (get _ _ target_raw F)(get _ _ target_six F)large(get _ _ six_price F)
   (and_left _ _ _(and_right _ _ _(current arg)))(body_scope _ _ _ _ _ F src)(cut arg)
   (transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(within _ _ _ _ _ 0 src))(source_size G e 6 F))
   grade(from_source G e 6 _ _ ltac:(lia)F digit)(and_left _ _ _(and_right _ _ _(and_right _ _ _(current arg))))
   (from_source G e 6 _ _ ltac:(lia)F full)).
Qed.
Definition literal_size G e t (F:derives G(frame e))(h:ArithmeticTermTowerBounds.height t<=256)
 (fixed:subst_term(fun _=>Zero)t=t):derives G(Le t(e 18)).
Proof. pose proof(Workspace.pay G t(fun _=>Zero)(e 6)h(fun _=>zero _ _))as b;rewrite fixed in b.
 exact(transitive _ _ _ _ b(transitive _ _ _ _ (get _ _ seed_price F)(grow G e 1 5 ltac:(lia)F))). Qed.

Definition sort D G e n k u w a i h z (F:derives G(frame e))(arg:operand D G e n k u w)
 (src:derives G(erases(e 1)(e 2)(Succ n)(sort a)(universe h)))
 (full:derives G(sub(e 3)(e 4)k u(sort a)z))(digit:derives G(original(e 3)(e 4)Natural[a;i]))
 (high:derives G(original(e 3)(e 4)Natural[h;plus3 i])):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w(universe h)z).
Proof.
 eapply(canon _ _ _ _ _ _ _ _ _ _ F(current arg)(cut arg)src).
 pose(sc:=and_left _ _ _(and_right _ _ _(current arg))).
 eapply(Links.zero_shift _ _ _ _ _ _ _ _ (get _ _ seed_raw F)(get _ _ answer_raw F)(get _ _ shift_total F)sc).
 intros J f v mv link;pose proof(mv _ F)as p;rewrite frame_ren in p;pose(e':=Frame.mapped(rn f)e).
 pose proof(mv _ sc)as s;change(derives J(rename_formula f(scoped(e 22)(e 23)n w)))in s;rewrite scope_ren in s.
 pose(codes:=Links.codes J (e' 22)(e' 23)(e' 10)(e' 11)(e' 14)(e' 15)(e' 20)(e' 21)(rn f n)(rn f w)v
 (get _ _ seed_raw p)(get _ _ answer_raw p)(get _ _ base_raw p)(get _ _ target_raw p)
 (get _ _ seed_answer p)(get _ _ answer_base p)(get _ _ base_price p)(get _ _ output_serial p)s link).
 pose proof(mv _ digit)as num;pose proof(mv _ high)as hi;unfold original in num,hi;rewrite fact_rename in num,hi.
 pose proof(mv _ full)as sub0;rewrite sub_ren in sub0;unfold TypingProgram.sort in sub0;rewrite ArithmeticArgumentPruning.unary_rename in sub0.
 pose(dn:=transitive _ _ _ _(mv _ (ArithmeticCallBounds.forget_successor _ _ _(within _ _ _ _ _ 0 src)))(source_size J e' 5 p)).
 pose(lw:=transitive _ _ _ _(within _ _ _ _ _ 1 link)(grow J e' 2 5 ltac:(lia)p)).
 pose(lv:=transitive _ _ _ _(within _ _ _ _ _ 2 link)(grow J e' 2 5 ltac:(lia)p)).
 pose(gr:=raw_size J e' 5 p).
 pose(big:=transitive _ _ _ _(get _ _ target_price p)(get _ _ target_six_width p)).
 pose(three:=literal_size J e'(nc 3)p ltac:(vm_compute;lia)eq_refl).
 pose(mark:=literal_size J e'(nc 1)p ltac:(vm_compute;lia)eq_refl).
 pose(dum:=literal_size J e' dummy p ltac:(vm_compute;lia)eq_refl).
 pose(hfit:=transitive _ _ _ _(within _ _ _ _ _ 0 hi)gr).
 rewrite result_ren;replace(rn f(universe h))with(universe(rn f h)) by (symmetry;exact(raw_ren esort (fun j=>if Nat.eqb j 3 then h else Zero)f)).
 eapply(Universe.sort_answer J (e' 20)(e' 21)(e' 12)(e' 13)(e' 18)(rn f n)(rn f k)(rn f u)(rn f w)v(rn f a)(rn f i)(rn f h)(rn f z)
 (get _ _ target_raw p)(get _ _ target_six p)).
 - exact(transitive _ _ _ _ (digits J e' p)(grow J e' 1 6 ltac:(lia)p)).
 - apply(slots _ _ [_;_;_;_;_;_;_;_;_;_]);exact(transitive _ _ _ _(mv _ (cut arg))dn,(lw,(lv,(mark,(hfit,(three,(dum,(dum,(dum,(dum,tt)))))))))).
 - apply(slots _ _ [_;_;_;_]);exact(dn,(transitive _ _ _ _(within _ _ _ _ _ 0 num)gr,(transitive _ _ _ _(within _ _ _ _ _ 1 num)gr,(hfit,tt)))).
 - exact(get _ _ target_price p).
 - exact big.
 - exact(copy J e' 2 6 _ _ ltac:(lia)ltac:(lia)p link).
 - exact(and_left _ _ _ codes).
 - exact(and_right _ _ _ codes).
 - exact(from_source J e' 6 _ _ ltac:(lia)p num).
 - exact(from_source J e' 6 _ _ ltac:(lia)p hi).
 - exact(from_source J e' 6 _ _ ltac:(lia)p sub0).
Qed.
Print Assumptions variable.
Print Assumptions sort.
