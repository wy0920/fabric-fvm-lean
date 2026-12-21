import FVMNew

#print axioms FVMNew.E2E.LxDiff_sbp
#print axioms FVMNew.E2E.J2main_le_energy_of_expanded
#print axioms FVMNew.E2E.J6vol_sbp
#print axioms FVMNew.E2E.abs_J3_clean_eps
#print axioms FVMNew.E2E.abs_J2corr_clean_tdiss
#print axioms FVMNew.E2E.volWeightGradRate_young
#print axioms FVMNew.E2E.dwC2Local_of_smooth
#print axioms FVMNew.E2E.sum_J7_sbp_le
#print axioms FVMNew.E2E.storage_raw_eq_master_terms
#print axioms FVMNew.E2E.master_tested_ineq
#print axioms FVMNew.E2E.J2ShiftCH_nonneg
#print axioms FVMNew.E2E.J2StepCH_nonneg
#print axioms FVMNew.E2E.J2_frozen_step_le
#print axioms FVMNew.E2E.Hmacro_weightShift_div_dt_le
#print axioms FVMNew.E2E.volWeightGradRate_young_explicit
#print axioms FVMNew.E2E.J2_closed_step
#print axioms FVMNew.E2E.sum_J2_closed
#print axioms FVMNew.E2E.abs_J4diff_closed
#print axioms FVMNew.E2E.abs_J4conv_closed
#print axioms FVMNew.E2E.abs_J4Master_closed
#print axioms FVMNew.E2E.abs_J5tan_le_closed
#print axioms FVMNew.E2E.abs_J5lag_le_closed
#print axioms FVMNew.E2E.abs_J5res_le_closed
#print axioms FVMNew.E2E.abs_J5_closed
#print axioms FVMNew.E2E.TestedPrefix.master_without_J2
#print axioms FVMNew.E2E.TestedPrefix.local_prefix
#print axioms FVMNew.E2E.ke_four_point
#print axioms FVMNew.E2E.j6GT_rate_sq
#print axioms FVMNew.E2E.j6GC_rate_sq
#print axioms FVMNew.E2E.j6GW_rate_sq
#print axioms FVMNew.E2E.abs_sum_J6_closed
#print axioms FVMNew.E2E.abs_sum_J7Robin_le
#print axioms FVMNew.E2E.abs_sum_J7Neumann_le
#print axioms FVMNew.E2E.abs_sum_J7_closed
#print axioms FVMNew.E2E.E0_endpoint_pair_budget
#print axioms FVMNew.E2E.TestedPrefix.masterSummed
#print axioms FVMNew.E2E.hom_sorption_radial
#print axioms FVMNew.E2E.hom_T_Ca_raw
#print axioms FVMNew.E2E.hom_macro_RHS_bound
#print axioms FVMNew.E2E.HomogeneousMacro.water_zero_of_gas_zero
#print axioms FVMNew.E2E.stepOp_zero_iff_homogeneous
#print axioms FVMNew.E2E.stepOp_eq_rhs_iff_schemeAt
#print axioms FVMNew.E2E.step_kernel_trivial
#print axioms FVMNew.E2E.step_existsUnique
#print axioms FVMNew.E2E.LocalTestedPrefix.actualGronwall
#print axioms FVMNew.E2E.mainH1Bounds_of_gronwall
#print axioms FVMNew.E2E.paperMesh_consequences
#print axioms FVMNew.E2E.trajectory_exists_of_step
#print axioms FVMNew.E2E.theorem1_step
#print axioms FVMNew.E2E.theorem1_exists_trajectory
#print axioms FVMNew.E2E.theorem1_paper_bound
#print axioms FVMNew.E2E.theorem1_e2e
#print axioms FVMNew.E2E.theorem1_constants_pos

#check_failure FVMNew.E2E.boundarySBPDataOf
#check_failure FVMNew.E2E.J2_clean_step_final
#check_failure FVMNew.E2E.sum_J2_J3_J7_J4diff_clean_single_of_c_bound
