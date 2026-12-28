//! The first module `a` is not there in a normal build, so the component writes 0.
#[cfg(test)]
mod a {
    pub mod c;
    pub mod p {
        #[starknet::component]
        pub mod store {
            use starknet::storage::StoragePointerWriteAccess;

            #[storage]
            pub struct Storage {
                pub v: u8,
            }

            #[event]
            #[derive(Drop, starknet::Event)]
            pub enum Event {}

            #[generate_trait]
            pub impl Inner<TContractState, +HasComponent<TContractState>> of InnerTrait<TContractState> {
                fn go(ref self: ComponentState<TContractState>, x: u8) {
                    self.v.write(x);
                }
            }
        }
    }
}
mod a {
    pub mod c;
    pub mod p {
        #[starknet::component]
        pub mod store {
            use starknet::storage::StoragePointerWriteAccess;

            #[storage]
            pub struct Storage {
                pub v: u8,
            }

            #[event]
            #[derive(Drop, starknet::Event)]
            pub enum Event {}

            #[generate_trait]
            pub impl Inner<TContractState, +HasComponent<TContractState>> of InnerTrait<TContractState> {
                fn go(ref self: ComponentState<TContractState>, x: u8) {
                    self.v.write(0);
                }
            }
        }
    }
}
